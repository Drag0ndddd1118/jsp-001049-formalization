import JSP1049.CanonCertComplete
import OAI.NumberTheory.EffectiveVojta.ProjectiveEquations

/-!
# Oracle-Free Curve Input and `Partrec` Canonical Certificate Search

Defines the oracle-free input `CurveInput := ((Coeff × Coeff) × Coeff) × (ℕ × List Poly)`
representing `(((q_K, emb_KL), q_L), (n, Fs_K))`, proves `CurveChartEncoding.toEqProjective`,
and builds the `Partrec` search `findCanonCert` that finds a valid `CanonCert` by bounded
search over `Denumerable.ofNat CanonCert`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.EffectiveVojta

namespace JSP1049

/-- Oracle-free input for Algorithmic Mordell:
`(((q_K, emb_KL), q_L), (n, Fs_K))`, where
- `q_K` encodes the base number field `K = ℚ(α)`,
- `emb_KL` encodes `α ∈ L` as a polynomial in `β`,
- `q_L` encodes the extension number field `L = ℚ(β)`,
- `(n, Fs_K)` encodes `X ↪ ℙ^{n-1}_K` via homogeneous polynomials over `K`. -/
abbrev CurveInput := ((Coeff × Coeff) × Coeff) × (ℕ × List Poly)

/-- Geometric and arithmetic encoding predicate for `CurveInput`. -/
structure CurveInput.Encodes (inp : CurveInput)
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp K) [IsProper π]
    (_hsm : SmoothN π 1) (emb : ProjectiveEmbedding π) (α : K) (β : L) : Prop where
  hqK : inp.1.1.1.Represents α
  hembKL : Coeff.eval inp.1.1.2 β = algebraMap K L α
  hqL : inp.1.2.Represents β
  hchart : CurveChartEncoding inp.1.1.1 α hqK inp.2.1 inp.2.2 π emb

/-! ## 1. From `CurveChartEncoding` to `EqProjective.Encodes` -/

private theorem patch_eval_dehomog {K F : Type} [Field K] [Field F] [Algebra K F]
    {X : Scheme.{0}} {π : X ⟶ sp K} (emb : ProjectiveEmbedding π)
    (i : Fin emb.n) (x : X.pt F) (hx : x.support ∈ (emb.patch i).U)
    (hπ : π.pt x = Sp.pt (algebraMap K F)) (α : K) (p : Poly) :
    x.eval ((emb.patch i).eval ((polyDehomogenize i.val p).val α (emb.patch i).n)) =
      (p.val α emb.n).eval₂ (π.pt x).toRingHom ((emb.patch i).ev x) := by
  have hi_n : i.val < (emb.patch i).n := i.isLt
  have h1 : x.eval ((emb.patch i).eval ((polyDehomogenize i.val p).val α (emb.patch i).n)) =
      Poly.eval (polyDehomogenize i.val p) (algebraMap K F α) ((emb.patch i).coord x) :=
    (poly_eval_eq_patch_eval (emb.patch i) α x hπ (polyDehomogenize i.val p)).symm
  have h2 : Poly.eval (polyDehomogenize i.val p) (algebraMap K F α) ((emb.patch i).coord x) =
      ((polyDehomogenize i.val p).val α (emb.patch i).n).eval₂ (algebraMap K F) ((emb.patch i).ev x) := by
    have hev_ofFn : List.ofFn ((emb.patch i).ev x) = (emb.patch i).coord x := by
      simp [Patch.ev, Patch.coord]
    rw [← hev_ofFn, Poly.eval_ofFn']
  rw [h1, h2, polyDehomogenize_val hi_n]
  have hr : (π.pt x).toRingHom = algebraMap K F := by
    rw [hπ, Sp.toRingHom_pt]
  rw [hr]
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

private theorem evalOs_germOs_specMap {X : Scheme.{0}} {U : X.Opens} (haff : IsAffineOpen U)
    {F : Type} [Field F] (φ : Γ(X, U) →+* F) (s : Γ(X, U)) :
    let x_hom : Sp F ⟶ X := Spec.map (CommRingCat.ofHom φ) ≫ haff.isoSpec.inv ≫ U.ι
    let x_pt : X.pt F := ⟨x_hom⟩
    have hx : x_pt.support ∈ U := by
      change (U.ι.base ((haff.isoSpec.inv.base ((Spec.map (CommRingCat.ofHom φ)).base _)))) ∈ U
      exact ((haff.isoSpec.inv.base ((Spec.map (CommRingCat.ofHom φ)).base _))).2
    x_pt.evalOs (X.germOs U x_pt.support hx s) = φ s := by
  intro x_hom x_pt hx
  let q_pt : (Spec (.of Γ(X, U))).pt F := ⟨Spec.map (CommRingCat.ofHom φ)⟩
  have h1 : x_pt = (haff.isoSpec.inv ≫ U.ι).pt q_pt := rfl
  have htop : (haff.isoSpec.inv ≫ U.ι) ⁻¹ᵁ U = ⊤ := by
    ext z; simp
  have h_le : ⊤ ≤ (haff.isoSpec.inv ≫ U.ι) ⁻¹ᵁ U := le_of_eq htop.symm
  have hq_ev : x_pt.evalOs (X.germOs U x_pt.support hx s) =
      q_pt.evalOs ((Spec (.of Γ(X, U))).germOs ⊤ q_pt.support (Set.mem_univ _)
        (((haff.isoSpec.inv ≫ U.ι).appLE U ⊤ h_le).hom s)) := by
    change ((haff.isoSpec.inv ≫ U.ι).pt q_pt).evalOs
      (X.germOs U ((haff.isoSpec.inv ≫ U.ι).pt q_pt).support hx s) = _
    rw [Scheme.pt.evalOs_pt]
    have hx' : (haff.isoSpec.inv ≫ U.ι) q_pt.support ∈ U := hx
    change q_pt.evalOs ((haff.isoSpec.inv ≫ U.ι).mapOs q_pt.support
      (X.germOs U ((haff.isoSpec.inv ≫ U.ι) q_pt.support) hx' s)) = _
    rw [Scheme.Hom.mapOs_germOs]
    congr 1
    exact ((Spec (.of Γ(X, U))).germOs_res (homOfLE h_le) q_pt.support trivial
      (((haff.isoSpec.inv ≫ U.ι).app U).hom s)).symm
  rw [hq_ev]
  have h_iso_app : (((haff.isoSpec.inv ≫ U.ι).appLE U ⊤ h_le).hom s) =
      (Scheme.ΓSpecIso (.of Γ(X, U))).inv.hom s := by
    have h_eq : (haff.isoSpec.inv ≫ U.ι).appLE U ⊤ h_le =
        (Scheme.ΓSpecIso (.of Γ(X, U))).inv := by
      rw [← Scheme.Hom.appLE_appTop haff.isoSpec.inv U.ι U U.ι_preimage_self.ge,
        ← U.topIso_inv_eq_appLE, haff.isoSpec_inv_appTop]
      simp only [Iso.inv_hom_id_assoc]
      rfl
    rw [h_eq]
  rw [h_iso_app]
  change q_pt.evalOs ((Spec (.of Γ(X, U))).germOs ⊤ q_pt.support trivial (Sp.global s)) = φ s
  rw [← Sp.raw_eq_germ]
  change q_pt.eval (Sp.raw s) = φ s
  rw [Sp.eval_raw]
  change (Sp.pt φ).toRingHom s = φ s
  rw [Sp.toRingHom_pt]

/-- A `CurveChartEncoding` implies `EqProjective.Encodes (n, Fs) α emb`. -/
theorem CurveChartEncoding.toEqProjective {K : Type} [Field K] [NumberField K]
    {q : Coeff} {α : K} (hq : q.Represents α)
    {n : ℕ} {Fs : List Poly} {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp K)
    {emb : ProjectiveEmbedding π} (henc : CurveChartEncoding q α hq n Fs π emb) :
    EqProjective.Encodes (n, Fs) α emb := by
  have hne := henc.n_eq
  subst hne
  refine ⟨rfl, ?_⟩
  let B : List (MvPolynomial (Fin emb.n) K) := Fs.map fun p => p.val α emb.n
  have hB_hom : emb.Homogeneous B := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨F, hF, rfl⟩
    exact henc.Fs_homog F hF
  refine ⟨hB_hom, Set.ext fun y => ?_⟩
  constructor
  · intro hy
    let y_pt := emb.ambient.ptRes y
    have hy_supp : y_pt.support = y := Scheme.pt.support_ptRes y
    let b : (Sp K).pt (emb.ambient.residueField y) := (CategoryTheory.Limits.prod.fst : emb.ambient ⟶ _).pt y_pt
    let z : (PSpace emb.ι).pt (emb.ambient.residueField y) := (CategoryTheory.Limits.prod.snd : emb.ambient ⟶ _).pt y_pt
    obtain ⟨v, hv⟩ := PSpace.exists_rep z
    have hv_nz : ∃ k : Fin emb.n, v (emb.index k) ≠ 0 := by
      obtain ⟨j, hj⟩ := hv.unimod.exists_isUnit
      obtain ⟨k, rfl⟩ := emb.index.surjective j
      exact ⟨k, hj.ne_zero⟩
    obtain ⟨i, hi_nz⟩ := hv_nz
    let u : Fin emb.n → emb.ambient.residueField y := fun k => (v (emb.index i))⁻¹ * v (emb.index k)
    have hui : u i = 1 := inv_mul_cancel₀ hi_nz
    have hu_rep : PSpace.Rep z (u ∘ emb.index.symm) := by
      have hsc := hv.unit_smul (Units.mk0 (v (emb.index i))⁻¹ (inv_ne_zero hi_nz))
      convert hsc using 1
      funext j
      simp [u, smul_eq_mul]
    have hy_mem_supp : y_pt.support ∈ (emb.zeroIdeal B hB_hom).support := by rwa [hy_supp]
    have hB_zero := (ProjectiveEmbedding.mem_support_iff hB_hom y_pt hu_rep).mp hy_mem_supp
    let φ_u : MvPolynomial (Fin emb.n) K →+* emb.ambient.residueField y :=
      MvPolynomial.eval₂Hom b.toRingHom u
    have hker_le : RingHom.ker (emb.patch i).substitution ≤ RingHom.ker φ_u := by
      have hker_i : RingHom.ker (emb.patch i).substitution =
          Ideal.span ((fun g : Poly => g.val α (emb.patch i).n) '' {g | g ∈ chartGens q emb.n i.val Fs}) :=
        henc.ker_eq i
      rw [hker_i]
      change Ideal.span ((fun g : Poly => g.val α emb.n) '' {g | g ∈ chartGens q emb.n i.val Fs}) ≤
        RingHom.ker φ_u
      rw [Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      simp only [chartGens, List.mem_cons, List.mem_map] at hg
      rcases hg with rfl | ⟨F, hF, rfl⟩
      · change φ_u ((polySub q emb.n (polyVar i.val) polyOne).val α emb.n) = 0
        rw [polySub_val hq, polyVar_val α i.isLt, polyOne_val]
        simp [φ_u, hui]
      · change φ_u ((polyDehomogenize i.val F).val α emb.n) = 0
        rw [polyDehomogenize_val i.isLt]
        have hev : (MvPolynomial.eval₂Hom b.toRingHom u)
            (MvPolynomial.aeval (fun j : Fin emb.n =>
              if j.val = i.val then (1 : MvPolynomial (Fin emb.n) K) else MvPolynomial.X j)
              (F.val α emb.n)) = φ_u (F.val α emb.n) := by
          change ((MvPolynomial.eval₂Hom b.toRingHom u).comp
            (MvPolynomial.aeval (fun j : Fin emb.n =>
              if j.val = i.val then (1 : MvPolynomial (Fin emb.n) K) else MvPolynomial.X j)).toRingHom)
              (F.val α emb.n) = φ_u (F.val α emb.n)
          congr 1
          apply MvPolynomial.ringHom_ext
          · intro c
            change (MvPolynomial.eval₂Hom b.toRingHom u)
                ((MvPolynomial.aeval (fun j : Fin emb.n =>
                  if j.val = i.val then (1 : MvPolynomial (Fin emb.n) K) else MvPolynomial.X j))
                  (MvPolynomial.C c)) =
              (MvPolynomial.eval₂Hom b.toRingHom u) (MvPolynomial.C c)
            rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
          · intro j
            change (MvPolynomial.eval₂Hom b.toRingHom u)
                ((MvPolynomial.aeval (fun j : Fin emb.n =>
                  if j.val = i.val then (1 : MvPolynomial (Fin emb.n) K) else MvPolynomial.X j))
                  (MvPolynomial.X j)) =
              (MvPolynomial.eval₂Hom b.toRingHom u) (MvPolynomial.X j)
            rw [MvPolynomial.aeval_X]
            split_ifs with hj
            · have hji : j = i := Fin.ext hj
              rw [RingHom.map_one, MvPolynomial.eval₂Hom_X', hji, hui]
            · rfl
        change (MvPolynomial.eval₂Hom b.toRingHom u) _ = 0
        rw [hev]
        exact hB_zero (F.val α emb.n) (List.mem_map_of_mem hF)
    let φ_quot : MvPolynomial (Fin (emb.patch i).n) K ⧸ RingHom.ker (emb.patch i).substitution →+*
        emb.ambient.residueField y :=
      Ideal.Quotient.lift _ φ_u (fun _ ha => hker_le ha)
    let e_quot := RingHom.quotientKerEquivOfSurjective (emb.patch i).substitution_surjective
    let φ_B : Γ(X, (emb.patch i).U) →+* emb.ambient.residueField y := φ_quot.comp e_quot.symm.toRingHom
    have hφ_B : ∀ p, φ_B ((emb.patch i).substitution p) = φ_u p := fun p => by
      simp only [φ_B, RingHom.coe_comp, Function.comp_apply]
      have heq : e_quot.symm ((emb.patch i).substitution p) = Ideal.Quotient.mk _ p := by
        apply e_quot.injective
        simp [e_quot]
      change φ_quot (e_quot.symm ((emb.patch i).substitution p)) = φ_u p
      rw [heq]
      rfl
    let x_hom : Sp (emb.ambient.residueField y) ⟶ X :=
      Spec.map (CommRingCat.ofHom φ_B) ≫ (emb.patch i).aff.isoSpec.inv ≫ (emb.patch i).U.ι
    let x_pt : X.pt (emb.ambient.residueField y) := ⟨x_hom⟩
    have hx_U : x_pt.support ∈ (emb.patch i).U := by
      change x_hom.base (IsLocalRing.closedPoint (emb.ambient.residueField y)) ∈ (emb.patch i).U
      exact ((emb.patch i).aff.isoSpec.inv.base ((Spec.map (CommRingCat.ofHom φ_B)).base _)).2
    have hx_ev_fn : ∀ p : MvPolynomial (Fin (emb.patch i).n) K,
        x_pt.eval ((emb.patch i).eval p) = φ_u p := fun p => by
      change x_pt.evalOs ((emb.patch i).eval p x_pt.support) = φ_u p
      rw [← (emb.patch i).corr_substitution p x_pt.support hx_U]
      rw [evalOs_germOs_specMap (emb.patch i).aff φ_B ((emb.patch i).substitution p), hφ_B p]
    have hx_π : π.pt x_pt = b := by
      apply Sp.ptEquiv.injective
      change (π.pt x_pt).toRingHom = b.toRingHom
      ext c
      have hev := (emb.patch i).chart.eval_ev x_pt (MvPolynomial.C c)
      rw [MvPolynomial.eval₂_C] at hev
      rw [← hev]
      exact (hx_ev_fn (MvPolynomial.C c)).trans (MvPolynomial.eval₂_C _ _ _)
    have hx_ev : (emb.patch i).ev x_pt = u := by
      funext k
      have hk := hx_ev_fn (MvPolynomial.X k)
      have hX : φ_u (MvPolynomial.X ⟨k.val, k.isLt⟩) = u k := by
        simp only [φ_u, MvPolynomial.eval₂Hom_X']
        congr 1
      have hev_k : (emb.patch i).ev x_pt k = x_pt.eval ((emb.patch i).eval (MvPolynomial.X k)) := by
        rw [(emb.patch i).chart.eval_ev x_pt (MvPolynomial.X k), MvPolynomial.eval₂_X]
      rw [hev_k, hk]
      exact hX
    have hx_rep : emb.Rep x_pt u := (emb.patch_iff.mp ⟨hx_U, hx_ev⟩).1
    have hj_eq : emb.j.pt x_pt = z := PSpace.Rep.unique hx_rep hu_rep
    have hincl : emb.inclusion.pt x_pt = y_pt := by
      apply Scheme.pt.ext
      change x_pt.hom ≫ CategoryTheory.Limits.prod.lift π emb.j = y_pt.hom
      apply CategoryTheory.Limits.prod.hom_ext
      · simp only [Category.assoc, CategoryTheory.Limits.prod.lift_fst]
        exact congrArg Scheme.pt.hom hx_π
      · simp only [Category.assoc, CategoryTheory.Limits.prod.lift_snd]
        exact congrArg Scheme.pt.hom hj_eq
    refine ⟨x_pt.support, ?_⟩
    rw [← Scheme.pt.support_pt, hincl, hy_supp]
  · rintro ⟨x, rfl⟩
    let x_pt := X.ptRes x
    have hx_supp : x_pt.support = x := Scheme.pt.support_ptRes x
    obtain ⟨p_cov, hp_cov, hx_U⟩ := emb.patches_cover x
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp_cov
    have hx_pt_U : x_pt.support ∈ (emb.patch i).U := hx_supp.symm ▸ hx_U
    have hrep := emb.rep_patch hx_pt_U
    rw [← hx_supp]
    apply (ProjectiveEmbedding.mem_preimage_support_iff hB_hom hrep).mpr
    intro p hp
    rcases List.mem_map.mp hp with ⟨F, hF, rfl⟩
    let _ : Algebra K (X.residueField x) := (π.pt x_pt).toRingHom.toAlgebra
    have hπ : π.pt x_pt = Sp.pt (algebraMap K (X.residueField x)) :=
      (Sp.pt_toRingHom (π.pt x_pt)).symm
    have hpd : x_pt.eval ((emb.patch i).eval ((polyDehomogenize i.val F).val α (emb.patch i).n)) =
        (F.val α emb.n).eval₂ (π.pt x_pt).toRingHom ((emb.patch i).ev x_pt) :=
      patch_eval_dehomog emb i x_pt hx_pt_U hπ α F
    change (F.val α emb.n).eval₂ (π.pt x_pt).toRingHom ((emb.patch i).ev x_pt) = 0
    rw [← hpd]
    have hker : (polyDehomogenize i.val F).val α (emb.patch i).n ∈
        RingHom.ker (emb.patch i).substitution := by
      rw [henc.ker_eq i]
      exact Ideal.subset_span ⟨polyDehomogenize i.val F,
        List.mem_cons_of_mem _ (List.mem_map_of_mem hF), rfl⟩
    have h0 : (emb.patch i).eval ((polyDehomogenize i.val F).val α (emb.patch i).n) x_pt.support = 0 := by
      rw [← (emb.patch i).corr_substitution _ _ hx_pt_U, RingHom.mem_ker.mp hker, map_zero]
    change x_pt.evalOs ((emb.patch i).eval _ x_pt.support) = 0
    rw [h0, map_zero]

/-! ## 2. `Partrec` search for `CanonCert` -/

section Computability

set_option synthInstance.maxSize 4096

/-- Computable search for a valid `CanonCert` by enumerating `Denumerable.ofNat CanonCert`. -/
def findCanonCert : Coeff × ℕ × List Poly →. CanonCert := fun inp =>
  (Nat.rfind fun k => checkCanonCert inp.1 inp.2.1 inp.2.2 (Denumerable.ofNat CanonCert k)).map
    (Denumerable.ofNat CanonCert)

theorem partrec_findCanonCert : Partrec findCanonCert := by
  have hof : Computable (Denumerable.ofNat CanonCert) := (Primrec.ofNat CanonCert).to_comp
  have hcc : Computable (fun p : (Coeff × ℕ) × List Poly × CanonCert =>
      checkCanonCert p.1.1 p.1.2 p.2.1 p.2.2) := computable_checkCanonCert
  have hchk : Computable₂ (fun (inp : Coeff × ℕ × List Poly) (k : ℕ) =>
      checkCanonCert inp.1 inp.2.1 inp.2.2 (Denumerable.ofNat CanonCert k)) :=
    (hcc.comp (Computable.pair
      (Computable.pair (Computable.fst.comp Computable.fst)
        (Computable.fst.comp (Computable.snd.comp Computable.fst)))
      (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (hof.comp Computable.snd)))).to₂
  have hr : Partrec (fun inp : Coeff × ℕ × List Poly =>
      Nat.rfind fun k => checkCanonCert inp.1 inp.2.1 inp.2.2 (Denumerable.ofNat CanonCert k)) :=
    Partrec.rfind hchk
  exact hr.map (hof.comp Computable.snd)

theorem findCanonCert_sound {q : Coeff} {n : ℕ} {Fs : List Poly} {cert : CanonCert}
    (hmem : cert ∈ findCanonCert (q, n, Fs)) :
    checkCanonCert q n Fs cert = true := by
  unfold findCanonCert at hmem
  obtain ⟨k, hk, rfl⟩ := (Part.mem_map_iff (Denumerable.ofNat CanonCert)).mp hmem
  simpa using (Nat.mem_rfind.mp hk).1

theorem findCanonCert_terminates {K : Type} [Field K] [NumberField K]
    {q : Coeff} {α : K} (hq : q.Represents α)
    {n : ℕ} {Fs : List Poly} {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp K) [IsProper π]
    (hsm : SmoothN π 1) (emb : ProjectiveEmbedding π)
    (henc : CurveChartEncoding q α hq n Fs π emb)
    (hdim_sec : 2 ≤ OAI.NumberTheory.Vojta.dimensionOfSections π
      (Geometry.Bridge.sheaf (Geometry.canonical π)))
    (hkrull : topologicalKrullDim X = 1) :
    ∃ cert ∈ findCanonCert (q, n, Fs), checkCanonCert q n Fs cert = true := by
  obtain ⟨cert0, hcert0⟩ := canonCert_exists_valid hq π hsm emb henc hdim_sec hkrull
  let k0 := Encodable.encode cert0
  have hdom : (Nat.rfind fun k => checkCanonCert q n Fs (Denumerable.ofNat CanonCert k)).Dom := by
    refine Nat.rfind_dom.mpr ⟨k0, ?_, fun _ => trivial⟩
    change true ∈ (Part.some (checkCanonCert q n Fs (Denumerable.ofNat CanonCert k0)))
    rw [Part.mem_some_iff, Denumerable.ofNat_encode, hcert0]
  obtain ⟨k, hk⟩ := Part.dom_iff_mem.mp hdom
  let cert := Denumerable.ofNat CanonCert k
  have hmem : cert ∈ findCanonCert (q, n, Fs) := Part.mem_map _ hk
  exact ⟨cert, hmem, findCanonCert_sound hmem⟩

end Computability

end JSP1049
