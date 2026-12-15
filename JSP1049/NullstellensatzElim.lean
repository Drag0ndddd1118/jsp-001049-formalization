import JSP1049.VojtaCut

/-!
# Nullstellensatz Univariate Elimination for `JSP-001049`

Given `CurveInput`, `CanonCert`, and `cut : Cut` from `VojtaCut`, this module:
1. Checks an `ElimCert := List (List (Coeff × IdealWit))` certifying that on every chart `i < n`
   and for every coordinate `k < n`, there is a nonzero univariate polynomial `g_k : Coeff`
   lying in `Ideal.span (chartGens q n i Fs ++ [cutPolyAt cut i])`.
2. Implements a `Partrec` search `findElimCert` via `Nat.rfind` and proves termination from
   `exists_univar_elim_of_nonzero_on_curve` (on nonempty charts) and `exists_idealWit` (on empty
   charts, where `1 ∈ Ideal.span (chartGens q n i Fs)`).
3. Proves `univar_root_of_idealMem` so that EVERY `L`-rational point on `X` — whether inside `Z`
   (via `ElimCert`) or outside `Z` (via `oc.2.2.1.2` from `CanonCert`) — has all affine
   coordinates as roots of certified nonzero univariate polynomials over `K`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.EffectiveVojta

namespace JSP1049

set_option synthInstance.maxSize 4096

/-- Dehomogenization of `cut.homogeneous` on chart `i`. -/
def cutPolyAt (cut : Cut) (i : ℕ) : Poly :=
  polyDehomogenize i cut.homogeneous

/-- Univariate elimination certificate: for each chart `i < n` and coordinate `k < n`,
a nonzero univariate polynomial `g : Coeff` and an `IdealWit` for `univarToPoly k g`. -/
abbrev ElimCert := List (List (Coeff × IdealWit))

/-- Check that `ec` certifies nonzero univariate elimination polynomials in
`chartGens q n i Fs ++ [cutPolyAt cut i]` for every chart `i < n` and coordinate `k < n`. -/
def checkElimCert (q : Coeff) (n : ℕ) (Fs : List Poly) (cut : Cut) (ec : ElimCert) : Bool :=
  (ec.length == n) &&
  ((List.range n).all fun i =>
    let entry := ec.getD i []
    let gs := chartGens q n i Fs ++ [cutPolyAt cut i]
    (entry.length == n) &&
    ((List.range n).all fun k =>
      let ew := entry.getD k ([], (0, []))
      (!coeffIsZero ew.1) && checkIdealMem q n gs (univarToPoly k ew.1) ew.2))

section Computability

@[local effect] theorem eff_cutPolyAt : Eff cutPolyAt := by
  have hhom : Eff Cut.homogeneous := eff_iff_computable.mpr Cut.primrec_homogeneous.to_comp
  eff_intro cut i; unfold cutPolyAt polyDehomogenize; eff

@[local effect] theorem eff_checkElimCert :
    Eff (fun p : (Coeff × ℕ × List Poly × Cut) × ElimCert =>
      checkElimCert p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) := by
  have h1 : Eff coeffIsZero := eff_iff_computable.mpr computable_coeffIsZero
  have h2 : Eff chartGens := eff_chartGens
  have h3 : Eff univarToPoly := eff_univarToPoly
  have h4 : Eff checkIdealMem := eff_checkIdealMem
  eff_intro p
  unfold checkElimCert
  eff

theorem computable_checkElimCert :
    Computable (fun p : (Coeff × ℕ × List Poly × Cut) × ElimCert =>
      checkElimCert p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) :=
  eff_iff_computable.mp eff_checkElimCert

end Computability

/-- `Partrec` search for a valid `ElimCert` via `Nat.rfind`. -/
def findElimCert : (Coeff × ℕ × List Poly × Cut) →. ElimCert := fun p =>
  (Nat.rfind (fun m =>
    Part.some (checkElimCert p.1 p.2.1 p.2.2.1 p.2.2.2 (Denumerable.ofNat ElimCert m)))).map
    (Denumerable.ofNat ElimCert)

theorem partrec_findElimCert : Partrec findElimCert := by
  refine Partrec.map ?_ (Computable.comp (Primrec.ofNat ElimCert).to_comp Computable.snd)
  refine Partrec.rfind ?_
  exact (computable_checkElimCert.comp
    (Computable.pair Computable.fst
      ((Primrec.ofNat ElimCert).to_comp.comp Computable.snd))).to₂.partrec

/-! ## 2. Soundness: certified ideal membership yields univariate roots in `L` -/

/-- If `checkIdealMem q n gs (univarToPoly k g) w = true` and `y : X.pt L` on chart `i`
vanishes on all `p ∈ gs`, then `(emb.patch i).ev y ⟨k, hk'⟩` is a root of `g.evalPoly α` in `L`. -/
theorem univar_root_of_idealMem
    {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L] [Algebra K L]
    {q : Coeff} {α : K} (hq : q.Represents α)
    {n : ℕ} {X : Scheme.{0}} (π : X ⟶ sp K) (emb : ProjectiveEmbedding π)
    (i : Fin emb.n) (hne : (emb.patch i).n = n)
    {gs : List Poly} {k : ℕ} (hk : k < n) {g : Coeff} {w : IdealWit}
    (hmem : checkIdealMem q n gs (univarToPoly k g) w = true)
    (y : X.pt L) (hπ : π.pt y = Sp.pt (algebraMap K L))
    (_hy_U : y.support ∈ (emb.patch i).U)
    (hgs_zero : ∀ p ∈ gs, y.eval ((emb.patch i).eval (p.val α (emb.patch i).n)) = 0) :
    Polynomial.aeval ((emb.patch i).ev y ⟨k, hne ▸ hk⟩)
      ((Coeff.val g).map (algebraMap ℚ L)) = 0 := by
  have hk' : k < (emb.patch i).n := hne ▸ hk
  obtain ⟨m, hm_pow⟩ := checkIdealMem_sound hq hmem
  let φ : MvPolynomial (Fin (emb.patch i).n) K →+* L :=
    MvPolynomial.eval₂Hom (algebraMap K L) ((emb.patch i).ev y)
  have hφ_eval : ∀ p : MvPolynomial (Fin (emb.patch i).n) K,
      φ p = y.eval ((emb.patch i).eval p) := fun p => by
    rw [(emb.patch i).chart.eval_ev y p, hπ, Sp.toRingHom_pt]
    rfl
  have hI_le : Ideal.span ((fun g : Poly => g.val α (emb.patch i).n) '' {g | g ∈ gs}) ≤
      RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro _ ⟨q₀, hq₀, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, hφ_eval]
    exact hgs_zero q₀ hq₀
  have hpow_zero : φ (((univarToPoly k g).val α (emb.patch i).n) ^ m) = 0 := by
    apply RingHom.mem_ker.mp
    apply hI_le
    subst hne
    exact hm_pow
  rw [map_pow] at hpow_zero
  have hroot : φ ((univarToPoly k g).val α (emb.patch i).n) = 0 := eq_zero_of_pow_eq_zero hpow_zero
  rw [univarToPoly_val α hk' g, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂] at hroot
  simp only [φ, MvPolynomial.eval₂Hom_X'] at hroot
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hroot]
  congr 1
  exact Subsingleton.elim _ _

/-- If `checkCanonCert q n Fs cert = true` and `y : X.pt L` lies in `(emb.patch i).U`, then
there exists `oc ∈ (cert.2.1.getD i.val ((0, []), [])).2` with `y.eval ((emb.patch i).eval (oc.1.1.val α (emb.patch i).n)) ≠ 0`. -/
theorem exists_openCert_nonzero_at_pt
    {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    {q : Coeff} {α : K} (hq : q.Represents α)
    {n : ℕ} {Fs : List Poly} {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp K)
    (emb : ProjectiveEmbedding π) (henc : CurveChartEncoding q α hq n Fs π emb)
    {cert : CanonCert} (hcert : checkCanonCert q n Fs cert = true)
    (i : Fin emb.n) (y : X.pt L) (hπ : π.pt y = Sp.pt (algebraMap K L))
    (hy_U : y.support ∈ (emb.patch i).U) :
    ∃ oc ∈ (cert.2.1.getD i.val ((0, []), [])).2,
      y.eval ((emb.patch i).eval (oc.1.1.val α (emb.patch i).n)) ≠ 0 := by
  have hne := henc.n_eq
  subst hne
  have hi_lt : i.val < emb.n := i.isLt
  have hcert' := hcert
  simp only [checkCanonCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hcert'
  have hci := hcert'.2 i.val hi_lt
  have hcov : checkIdealMem q emb.n
      (chartGens q emb.n i.val Fs ++ (cert.2.1.getD i.val ((0, []), [])).2.map (fun oc => oc.1.1))
      polyOne (cert.2.1.getD i.val ((0, []), [])).1 = true :=
    hci.1.1
  obtain ⟨m, hm_pow⟩ := checkIdealMem_sound hq hcov
  by_contra h_all_zero
  push Not at h_all_zero
  let φ : MvPolynomial (Fin (emb.patch i).n) K →+* L :=
    MvPolynomial.eval₂Hom (algebraMap K L) ((emb.patch i).ev y)
  have hφ_eval : ∀ p : MvPolynomial (Fin (emb.patch i).n) K,
      φ p = y.eval ((emb.patch i).eval p) := fun p => by
    rw [(emb.patch i).chart.eval_ev y p, hπ, Sp.toRingHom_pt]
    rfl
  have hker : ∀ p ∈ RingHom.ker (emb.patch i).substitution, φ p = 0 := fun p hp => by
    rw [hφ_eval]
    change y.evalOs ((emb.patch i).eval p y.support) = 0
    rw [← (emb.patch i).corr_substitution p y.support hy_U, RingHom.mem_ker.mp hp, map_zero, map_zero]
  have hgs_zero : ∀ p ∈ chartGens q emb.n i.val Fs,
      y.eval ((emb.patch i).eval (p.val α (emb.patch i).n)) = 0 := fun p hp => by
    rw [← hφ_eval]
    apply hker
    rw [henc.ker_eq i]
    exact Ideal.subset_span ⟨p, hp, rfl⟩
  have hI_le : Ideal.span ((fun g : Poly => g.val α (emb.patch i).n) ''
      {g | g ∈ chartGens q emb.n i.val Fs ++
        (cert.2.1.getD i.val ((0, []), [])).2.map (fun oc => oc.1.1)}) ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro _ ⟨q₀, hq₀, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, hφ_eval]
    rcases List.mem_append.mp hq₀ with hq₀ | hq₀
    · exact hgs_zero q₀ hq₀
    · rcases List.mem_map.mp hq₀ with ⟨oc, hoc, rfl⟩
      exact h_all_zero oc hoc
  have h1 : φ ((polyOne.val α (emb.patch i).n) ^ m) = 0 := by
    apply RingHom.mem_ker.mp
    apply hI_le
    exact hm_pow
  rw [polyOne_val, one_pow, map_one] at h1
  exact one_ne_zero h1

/-! ## 3. Completeness: `findElimCert` terminates whenever `Z ≠ Set.univ` -/

private theorem patch_eval_dehomog_elim {K F : Type} [Field K] [Field F] [Algebra K F]
    {X : Scheme.{0}} {π : X ⟶ sp K} (emb : ProjectiveEmbedding π)
    (i : Fin emb.n) (x : X.pt F) (hx : x.support ∈ (emb.patch i).U)
    (hπ : π.pt x = Sp.pt (algebraMap K F)) (α : K) (p : Poly) :
    x.eval ((emb.patch i).eval ((polyDehomogenize i.val p).val α (emb.patch i).n)) =
      MvPolynomial.eval₂ (algebraMap K F) ((emb.patch i).ev x) (p.val α emb.n) := by
  rw [(emb.patch i).chart.eval_ev x _, hπ, Sp.toRingHom_pt]
  rw [show (polyDehomogenize i.val p).val α (emb.patch i).n =
      (polyDehomogenize i.val p).val α emb.n from rfl, polyDehomogenize_val i.isLt]
  change ((MvPolynomial.eval₂Hom (algebraMap K F) ((emb.patch i).ev x)).comp
      (MvPolynomial.aeval (fun j : Fin emb.n =>
        if j.val = i.val then (1 : MvPolynomial (Fin emb.n) K) else MvPolynomial.X j)).toRingHom)
      (p.val α emb.n) =
      (MvPolynomial.eval₂Hom (algebraMap K F) ((emb.patch i).ev x)) (p.val α emb.n)
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro c
    change (MvPolynomial.eval₂Hom (algebraMap K F) ((emb.patch i).ev x))
        ((MvPolynomial.aeval (fun j : Fin emb.n =>
          if j.val = i.val then (1 : MvPolynomial (Fin emb.n) K) else MvPolynomial.X j)) (MvPolynomial.C c)) =
      (MvPolynomial.eval₂Hom (algebraMap K F) ((emb.patch i).ev x)) (MvPolynomial.C c)
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    rfl
  · intro j
    change (MvPolynomial.eval₂Hom (algebraMap K F) ((emb.patch i).ev x))
        ((MvPolynomial.aeval (fun j : Fin emb.n =>
          if j.val = i.val then (1 : MvPolynomial (Fin emb.n) K) else MvPolynomial.X j)) (MvPolynomial.X j)) =
      (MvPolynomial.eval₂Hom (algebraMap K F) ((emb.patch i).ev x)) (MvPolynomial.X j)
    rw [MvPolynomial.aeval_X]
    split_ifs with hj
    · have hji : j = i := Fin.ext hj
      erw [hji, map_one, MvPolynomial.eval₂Hom_X', emb.patch_ev_self hx]
    · rfl

/-- Existence of a valid `ElimCert` from `CurveChartEncoding` and a proper closed locus `Z ≠ Set.univ`
cut out by `[cut.homogeneous.val α emb.n]`. -/
theorem elimCert_exists
    {K : Type} [Field K] [NumberField K]
    {q : Coeff} {α : K} (hq : q.Represents α)
    {n : ℕ} {Fs : List Poly}
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp K)
    (hdim : topologicalKrullDim X = 1)
    (emb : ProjectiveEmbedding π)
    (henc : CurveChartEncoding q α hq n Fs π emb)
    (cut : Cut) {Z : Set X}
    (hZ_cuts : emb.Cuts Z [cut.homogeneous.val α emb.n])
    (hZ_closed : IsClosed Z) (hZ_ne : Z ≠ Set.univ) :
    ∃ ec : ElimCert, checkElimCert q n Fs cut ec = true := by
  have hne := henc.n_eq
  subst hne
  have hchart : ∀ i : Fin emb.n, ∃ entry : List (Coeff × IdealWit),
      entry.length = emb.n ∧
      ∀ k : Fin emb.n,
        let ew := entry.getD k.val ([], (0, []))
        coeffIsZero ew.1 = false ∧
        checkIdealMem q emb.n (chartGens q emb.n i.val Fs ++ [cutPolyAt cut i.val])
          (univarToPoly k.val ew.1) ew.2 = true := by
    intro i
    by_cases hU : ((emb.patch i).U : Set X).Nonempty
    · have hf_nz : (cutPolyAt cut i.val).val α (emb.patch i).n ∉
          RingHom.ker (emb.patch i).substitution := by
        intro hf_ker
        have hx_ex : ∃ x ∈ (emb.patch i).U, x ∉ Z := by
          by_contra hsub
          push Not at hsub
          have hcl : ((emb.patch i).U : Set X) ⊆ Z := hsub
          have hdense : Dense ((emb.patch i).U : Set X) :=
            (emb.patch i).U.isOpen.dense hU
          have hZ_univ : Z = Set.univ :=
            Set.eq_univ_iff_forall.mpr fun z =>
              hZ_closed.closure_subset_iff.mpr hcl (hdense z)
          exact hZ_ne hZ_univ
        obtain ⟨x, hx_U, hx_notZ⟩ := hx_ex
        let x_pt := X.ptRes x
        have hx_supp : x_pt.support = x := Scheme.pt.support_ptRes x
        have hx_pt_U : x_pt.support ∈ (emb.patch i).U := hx_supp.symm ▸ hx_U
        have hsub_zero : (emb.patch i).substitution ((cutPolyAt cut i.val).val α (emb.patch i).n) = 0 :=
          RingHom.mem_ker.mp hf_ker
        have hev_zero : x_pt.eval ((emb.patch i).eval ((cutPolyAt cut i.val).val α (emb.patch i).n)) = 0 := by
          change x_pt.evalOs ((emb.patch i).eval ((cutPolyAt cut i.val).val α (emb.patch i).n) x_pt.support) = 0
          rw [← (emb.patch i).corr_substitution _ x_pt.support hx_pt_U, hsub_zero, map_zero, map_zero]
        let _ : Algebra K (X.residueField x) := (π.pt x_pt).toRingHom.toAlgebra
        have hπ : π.pt x_pt = Sp.pt (algebraMap K (X.residueField x)) :=
          (Sp.pt_toRingHom (π.pt x_pt)).symm
        have hcut_zero : MvPolynomial.eval₂ (π.pt x_pt).toRingHom ((emb.patch i).ev x_pt)
            (cut.homogeneous.val α emb.n) = 0 := by
          have hpd := patch_eval_dehomog_elim emb i x_pt hx_pt_U hπ α cut.homogeneous
          change x_pt.eval ((emb.patch i).eval ((polyDehomogenize i.val cut.homogeneous).val α (emb.patch i).n)) = 0 at hev_zero
          rw [hev_zero] at hpd
          simpa [hπ, Sp.toRingHom_pt] using hpd.symm
        have hrep := emb.rep_patch hx_pt_U
        have hmem_Z : x_pt.support ∈ Z := by
          rw [hZ_cuts.2 x_pt _ hrep]
          intro p hp
          rcases List.mem_singleton.mp hp with rfl
          exact hcut_zero
        exact hx_notZ (hx_supp ▸ hmem_Z)
      have hk_pair : ∀ k : Fin emb.n, ∃ ew : Coeff × IdealWit,
          coeffIsZero ew.1 = false ∧
          checkIdealMem q emb.n (chartGens q emb.n i.val Fs ++ [cutPolyAt cut i.val])
            (univarToPoly k.val ew.1) ew.2 = true := fun k => by
        obtain ⟨g, w, hgz, hmem⟩ :=
          exists_univar_elim_of_nonzero_on_curve hq π hdim emb henc i (cutPolyAt cut i.val) hf_nz k.val k.isLt
        exact ⟨(g, w), hgz, hmem⟩
      choose f hf using hk_pair
      refine ⟨List.ofFn f, List.length_ofFn, fun k => ?_⟩
      simpa using hf k
    · -- `(emb.patch i).U` is empty: `1 ∈ RingHom.ker (emb.patch i).substitution = Ideal.span (chartGens ...)`
      have hU_empty : (emb.patch i).U = ⊥ :=
        TopologicalSpace.Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx => hU ⟨x, hx⟩)
      have hsub_1 : (1 : MvPolynomial (Fin (emb.patch i).n) K) ∈ RingHom.ker (emb.patch i).substitution := by
        rw [RingHom.mem_ker, map_one]
        have : Subsingleton Γ(X, (emb.patch i).U) := by
          rw [hU_empty]
          exact inferInstance
        exact Subsingleton.elim _ _
      rw [henc.ker_eq i] at hsub_1
      have h1_span : (polyOne.val α emb.n) ∈
          Ideal.span ((fun g : Poly => g.val α emb.n) '' {g | g ∈ chartGens q emb.n i.val Fs ++ [cutPolyAt cut i.val]}) := by
        rw [polyOne_val]
        refine Ideal.span_mono ?_ hsub_1
        rintro _ ⟨g, hg, rfl⟩
        exact ⟨g, List.mem_append_left _ hg, rfl⟩
      have hk_pair : ∀ k : Fin emb.n, ∃ ew : Coeff × IdealWit,
          coeffIsZero ew.1 = false ∧
          checkIdealMem q emb.n (chartGens q emb.n i.val Fs ++ [cutPolyAt cut i.val])
            (univarToPoly k.val ew.1) ew.2 = true := fun k => by
        let g : Coeff := [(1, 1)]
        have hgz : coeffIsZero g = false := by decide
        have hmem_span : ((univarToPoly k.val g).val α emb.n) ∈
            Ideal.span ((fun g : Poly => g.val α emb.n) ''
              {g | g ∈ chartGens q emb.n i.val Fs ++ [cutPolyAt cut i.val]}) := by
          have hk_lt : k.val < emb.n := k.isLt
          rw [univarToPoly_val α hk_lt g, ← mul_one (Polynomial.aeval _ _), ← polyOne_val]
          exact Ideal.mul_mem_left _ _ h1_span
        obtain ⟨w, hw⟩ := exists_idealWit hq emb.n (chartGens q emb.n i.val Fs ++ [cutPolyAt cut i.val])
          (univarToPoly k.val g) 1 (by simpa using hmem_span)
        exact ⟨(g, w), hgz, hw⟩
      choose f hf using hk_pair
      refine ⟨List.ofFn f, List.length_ofFn, fun k => ?_⟩
      simpa using hf k
  choose F hF using hchart
  refine ⟨List.ofFn F, ?_⟩
  simp only [checkElimCert, Bool.and_eq_true, beq_iff_eq, List.length_ofFn, List.all_eq_true,
    List.mem_range, Bool.not_eq_true']
  refine ⟨trivial, fun i hi => ?_⟩
  have hFi := hF ⟨i, hi⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs
  · exact ⟨hFi.1, fun k hk => hFi.2 ⟨k, hk⟩⟩

/-- `findElimCert` terminates and returns a valid `ElimCert`. -/
theorem findElimCert_terminates_and_sound
    {K : Type} [Field K] [NumberField K]
    {q : Coeff} {α : K} (hq : q.Represents α)
    {n : ℕ} {Fs : List Poly}
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp K)
    (hdim : topologicalKrullDim X = 1)
    (emb : ProjectiveEmbedding π)
    (henc : CurveChartEncoding q α hq n Fs π emb)
    (cut : Cut) {Z : Set X}
    (hZ_cuts : emb.Cuts Z [cut.homogeneous.val α emb.n])
    (hZ_closed : IsClosed Z) (hZ_ne : Z ≠ Set.univ) :
    ∃ ec ∈ findElimCert (q, n, Fs, cut), checkElimCert q n Fs cut ec = true := by
  obtain ⟨ec₀, hec₀⟩ := elimCert_exists hq π hdim emb henc cut hZ_cuts hZ_closed hZ_ne
  let m₀ := Encodable.encode ec₀
  have hm₀ : checkElimCert q n Fs cut (Denumerable.ofNat ElimCert m₀) = true := by
    rw [Denumerable.ofNat_encode]
    exact hec₀
  have hdom : (Nat.rfind (fun m =>
      Part.some (checkElimCert q n Fs cut (Denumerable.ofNat ElimCert m)))).Dom :=
    Nat.rfind_dom.mpr ⟨m₀, by simpa using hm₀, fun _ => trivial⟩
  obtain ⟨m, hm⟩ := Part.dom_iff_mem.mp hdom
  refine ⟨Denumerable.ofNat ElimCert m, (Part.mem_map_iff (Denumerable.ofNat ElimCert)).mpr ⟨m, hm, rfl⟩, ?_⟩
  exact (Part.mem_some_iff.mp (Nat.mem_rfind.mp hm).1).symm

end JSP1049
