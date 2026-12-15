import JSP1049.CanonicalBridge
import JSP1049.CanonCert
import OAI.NumberTheory.EffectiveVojta.Problem
import OAI.NumberTheory.EffectiveVojta.ProjectivePatches
import OAI.NumberTheory.EffectiveVojta.GeneratingSectionTuples
import OAI.NumberTheory.EffectiveVojta.ProjectiveHeights
import OAI.NumberTheory.EffectiveVojta.HeightPresentation
import OAI.NumberTheory.EffectiveVojta.InterpretingHeights
import OAI.NumberTheory.EffectiveVojta.Geometry.GenericPoint
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula
import OAI.NumberTheory.Vojta.Comparison.LineBundle
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Log.Kaehler

/-!
# Soundness and Completeness of `CanonCert`

This file proves the two geometric bridge theorems for `CanonCert`:
1. `CanonCert.sound`: if `checkCanonCert q n Fs cert = true` on a smooth projective
   geometrically integral curve `X/K ↪ ℙ^{n-1}_K`, then `cert` induces a nonzero global
   canonical section `s₀ ∈ H⁰(X, ω_X)` and a globally generating tuple
   `ps : Fin m → H⁰(X, ω_X(d))` whose first `r` entries are `s₀ ⊗ x^α`, and
   `certHeightCodeAt n cert` realizes `ω_X(d)` with non-negative presentation height.
2. `CanonCert.exists_valid`: if `2 ≤ h⁰(X, ω_X)`, then a valid `CanonCert` exists.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.EffectiveVojta

namespace JSP1049

/-! ## 1. Rank-1 cotangent volume criterion -/

/-- On a 1-dimensional smooth variety (`SmoothN π 1`), any element `v : cotangent π x`
that spans `cotangent π x` over `X.Os x` has unit volume `h.cot.volume x (fun _ => v)`. -/
theorem isUnit_volume_of_span {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ sp K}
    (h : SmoothN π 1) (x : X) (v : cotangent π x)
    (hspan : Submodule.span (X.Os x) {v} = ⊤) :
    IsUnit (h.cot.volume x (fun _ : Fin 1 => v)) := by
  obtain ⟨z, hz⟩ := h.exists_chart x
  have hunit := h.volume_chart hz
  have hv_mem : cotangent.dx π x (z 0) ∈ Submodule.span (X.Os x) {v} := by
    rw [hspan]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_mem
  have hz_eq : (fun i : Fin 1 => cotangent.dx π x (z i)) = fun _ => c • v := by
    funext i
    fin_cases i
    exact hc.symm
  have hvol : h.volume x z = c * h.cot.volume x (fun _ : Fin 1 => v) := by
    change h.cot.volume x (fun i : Fin 1 => cotangent.dx π x (z i)) = _
    rw [hz_eq]
    have hupd : (fun _ : Fin 1 => c • v) = Function.update (fun _ : Fin 1 => v) 0 (c • v) := by
      funext i; fin_cases i; simp
    rw [hupd, (h.cot.volume x).map_update_smul]
    simp
  rw [hvol] at hunit
  exact isUnit_of_mul_isUnit_right hunit

/-! ## 2. Curve encoding predicate -/

/-- Predicate expressing that `(n, Fs)` encodes a smooth projective geometrically
integral curve `X/K ↪ ℙ^{n-1}_K` via `emb : ProjectiveEmbedding π` such that
on every standard affine patch `U_i`, `chartGens q n i Fs` generates `ker(patch.substitution)`. -/
structure CurveChartEncoding {K : Type} [Field K] [NumberField K]
    (q : Coeff) (α : K) (hq : q.Represents α)
    (n : ℕ) (Fs : List Poly)
    {X : Scheme.{0}} (π : X ⟶ sp K) (emb : ProjectiveEmbedding π) : Prop where
  n_eq : emb.n = n
  pos_n : 0 < n
  Fs_homog : ∀ F ∈ Fs, ∃ d, (F.val α n).IsHomogeneous d
  ker_eq : ∀ i : Fin emb.n,
    RingHom.ker (emb.patch i).substitution =
      Ideal.span ((fun g : Poly => g.val α emb.n) '' {g | g ∈ chartGens q emb.n i.val Fs})

/-! ## 3. Non-vanishing from univariate elimination -/

/-- If `f : Γ(X, U)` on a nonempty affine open `U = emb.stdOpen i` of a smooth projective
geometrically integral curve `X/K` has nonzero univariate polynomials `E_k(X_k)` in
`Ideal.span {f}`, then `f` does not vanish at `genericPoint X`. -/
theorem nonzero_at_generic_of_univar_elim {K : Type} [Field K] [NumberField K]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp K) [IsProper π]
    (hdim : topologicalKrullDim X = 1)
    (emb : ProjectiveEmbedding π)
    (i : Fin emb.n)
    (hUgen : genericPoint X ∈ (emb.patch i).U)
    (f : MvPolynomial (Fin (emb.patch i).n) K)
    (helim : ∀ k : Fin (emb.patch i).n, ∃ E : Polynomial K, E ≠ 0 ∧
      (emb.patch i).substitution (Polynomial.aeval (MvPolynomial.X k) E) ∈
        Ideal.span {(emb.patch i).substitution f}) :
    X.presheaf.germ (emb.patch i).U (genericPoint X) hUgen
      ((emb.patch i).substitution f) ≠ 0 := by
  intro hf0
  let := π.spFn.toAlgebra
  let g_ev : MvPolynomial (Fin (emb.patch i).n) K →+* X.Fn :=
    (X.presheaf.germ (emb.patch i).U (genericPoint X) hUgen).hom.comp
      (emb.patch i).substitution
  have hg_alg : ∀ c : K, g_ev (MvPolynomial.C c) = π.spFn c := by
    intro c
    change (X.presheaf.germ (emb.patch i).U (genericPoint X) hUgen).hom
        ((emb.patch i).substitution (MvPolynomial.C c)) = π.spFn c
    simp only [Patch.substitution, MvPolynomial.eval₂Hom_C, Geo.SectionCoordinates.scalar,
      Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
    have hgerm := TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE le_top) (genericPoint X) hUgen
      ((π.app ⊤).hom (Sp.global.toRingHom c))
    have hsp : X.presheaf.germ ⊤ (genericPoint X) trivial
        ((π.app ⊤).hom (Sp.global.toRingHom c)) =
        π.spCoord c (genericPoint X) := by
      have hπ : π = X.toSpecΓ ≫ Sp.map (π.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom) := by
        have hnat := Scheme.toSpecΓ_naturality π
        calc π = π ≫ 𝟙 (sp K) := (Category.comp_id π).symm
          _ = (π ≫ (sp K).toSpecΓ) ≫ Spec.map (Scheme.ΓSpecIso (.of K)).inv := by
                rw [Category.assoc, AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv (.of K)]
          _ = X.toSpecΓ ≫ (Spec.map π.appTop ≫ Spec.map (Scheme.ΓSpecIso (.of K)).inv) := by
                rw [hnat, Category.assoc]
          _ = X.toSpecΓ ≫ Sp.map (π.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom) := by
                rw [← Spec.map_comp]; rfl
      have h1 := congrFun (congrArg (fun f : X ⟶ sp K => f.spCoord c) hπ) (genericPoint X)
      rw [h1, Scheme.Hom.spCoord_comp_map, Scheme.Hom.spCoord_toSpecΓ]
      rfl
    exact hgerm.trans hsp
  have halg_X : ∀ k : Fin (emb.patch i).n, IsAlgebraic K (g_ev (MvPolynomial.X k)) := by
    intro k
    obtain ⟨E, hE0, hEmem⟩ := helim k
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hEmem
    refine ⟨E, hE0, ?_⟩
    have h1 : (X.presheaf.germ (emb.patch i).U (genericPoint X) hUgen).hom
        ((emb.patch i).substitution (Polynomial.aeval (MvPolynomial.X k) E)) = 0 := by
      rw [hc, map_mul, hf0, zero_mul]
    have h2 : g_ev (Polynomial.aeval (MvPolynomial.X k) E) = 0 := h1
    have h3 : Polynomial.aeval (g_ev (MvPolynomial.X k)) E =
        g_ev (Polynomial.aeval (MvPolynomial.X k) E) := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      ext c
      exact (hg_alg c).symm
    rw [h3, h2]
  have halg_Γ : ∀ r : Γ(X, (emb.patch i).U),
      let r_fn : X.Fn := X.presheaf.germ (emb.patch i).U (genericPoint X) hUgen r
      IsAlgebraic K r_fn := by
    intro r
    dsimp only []
    obtain ⟨p, rfl⟩ := (emb.patch i).substitution_surjective r
    change IsAlgebraic K (g_ev p)
    induction p using MvPolynomial.induction_on with
    | C c => exact (hg_alg c).symm ▸ isAlgebraic_algebraMap (A := X.Fn) c
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p k hp => rw [map_mul]; exact hp.mul (halg_X k)
  have halg_Fn : Algebra.IsAlgebraic K X.Fn := by
    refine ⟨fun a => ?_⟩
    have haff : IsAffineOpen (emb.patch i).U := (emb.patch i).aff
    let : Algebra Γ(X, (emb.patch i).U) X.Fn :=
      (X.presheaf.germ (emb.patch i).U (genericPoint X) hUgen).hom.toAlgebra
    have : IsLocalization (haff.primeIdealOf ⟨genericPoint X, hUgen⟩).asIdeal.primeCompl X.Fn :=
      haff.isLocalization_stalk ⟨genericPoint X, hUgen⟩
    obtain ⟨⟨r, d⟩, hrd⟩ := IsLocalization.surj
      (haff.primeIdealOf ⟨genericPoint X, hUgen⟩).asIdeal.primeCompl a
    have hd0 : algebraMap Γ(X, (emb.patch i).U) X.Fn d.1 ≠ 0 := by
      intro hd_zero
      have hunit : IsUnit (algebraMap Γ(X, (emb.patch i).U) X.Fn d.1) :=
        IsLocalization.map_units X.Fn d
      obtain ⟨u, hu⟩ := hunit
      have h1 : (1 : X.Fn) = 0 := by
        calc (1 : X.Fn)
            = (u.val : X.Fn) * (u.inv : X.Fn) := by rw [u.val_inv]
          _ = 0 := by
            have hu' : (u.val : X.Fn) = 0 := by
              rw [hu]; exact hd_zero
            rw [hu', zero_mul]
      exact one_ne_zero h1
    have hmul : a * algebraMap Γ(X, (emb.patch i).U) X.Fn d.1 =
        algebraMap Γ(X, (emb.patch i).U) X.Fn r := hrd
    have hdiv : a =
        algebraMap Γ(X, (emb.patch i).U) X.Fn r /
        algebraMap Γ(X, (emb.patch i).U) X.Fn d.1 :=
      eq_div_of_mul_eq hd0 hmul
    rw [hdiv]
    exact (halg_Γ r).mul (halg_Γ d.1).inv
  have : CharZero X.Fn := ⟨fun a b h =>
    Nat.cast_injective (R := K) (π.spFn.injective (by simpa using h))⟩
  have : IsScalarTower ℚ K X.Fn := IsScalarTower.of_algebraMap_eq fun q => by
    change algebraMap ℚ X.Fn q = π.spFn (algebraMap ℚ K q)
    have hq1 : algebraMap ℚ X.Fn q = (q : X.Fn) := rfl
    have hq2 : algebraMap ℚ K q = (q : K) := rfl
    rw [hq1, hq2, map_ratCast]
  have hQ : Algebra.IsAlgebraic ℚ X.Fn := Algebra.IsAlgebraic.trans (R := ℚ) (S := K) (A := X.Fn)
  let y : X.pt X.Fn := X.ptFn
  have hy : y.support = genericPoint X := X.support_ptFn
  obtain ⟨a, ha⟩ := OAI.NumberTheory.EffectiveVojta.Geometry.exists_transcendental_value π
    (by rw [hdim]; exact zero_lt_one) hy
  exact ha (by
    let ev := (y.evalFn hy).toRatAlgHom
    exact (isAlgebraic_algHom_iff ev ev.injective).mpr (hQ.isAlgebraic a))

/-! ## 4. Soundness of `CanonCert`: cover & local cotangent frames -/

/-- From `checkCanonCert q n Fs cert = true`, every point `x : X` lies in some standard
chart `(emb.patch i).U` and some principal open `D(oc.1.1)` of `cert`. -/
theorem canonCert_cover_mem {K : Type} [Field K] [NumberField K]
    {q : Coeff} {α : K} (hq : q.Represents α)
    {n : ℕ} {Fs : List Poly}
    {X : Scheme.{0}} (π : X ⟶ sp K)
    (emb : ProjectiveEmbedding π)
    (henc : CurveChartEncoding q α hq n Fs π emb)
    {cert : CanonCert} (hcert : checkCanonCert q n Fs cert = true)
    (x : X) :
    ∃ (i : Fin emb.n) (_hi : x ∈ (emb.patch i).U)
      (oc : OpenCert), oc ∈ (cert.2.1.getD i.val ((0, []), [])).2 ∧
      IsUnit ((emb.patch i).eval (oc.1.1.val α (emb.patch i).n) x) := by
  obtain ⟨p, hp_mem, hxp⟩ := emb.patches_cover x
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp_mem
  have hcert' := hcert
  simp only [checkCanonCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hcert'
  have hi_lt : i.val < n := henc.n_eq ▸ i.isLt
  have hci := hcert'.2 i.val hi_lt
  have hcov := hci.1.1
  set ci := cert.2.1.getD i.val ((0, []), [])
  set gs := chartGens q n i.val Fs
  set qs := ci.2.map (fun oc => oc.1.1)
  have h1_mem : (1 : MvPolynomial (Fin n) K) ∈ Ideal.span ((fun g : Poly => g.val α n) '' {g | g ∈ gs ++ qs}) := by
    obtain ⟨k, hk⟩ := checkIdealMem_sound hq hcov
    simpa [polyOne_val] using hk
  have hev_eq : ∀ (p : MvPolynomial (Fin (emb.patch i).n) K),
      (emb.patch i).eval p x =
        X.presheaf.germ (emb.patch i).U x hxp ((emb.patch i).substitution p) :=
    fun p => ((emb.patch i).corr_substitution p x hxp).symm
  have hev_gs : ∀ g ∈ gs, (emb.patch i).eval (g.val α (emb.patch i).n) x = 0 := by
    intro g hg
    rw [hev_eq]
    have hker : g.val α (emb.patch i).n ∈ RingHom.ker (emb.patch i).substitution := by
      rw [henc.ker_eq i]
      exact Ideal.subset_span ⟨g, by simpa [gs, henc.n_eq] using hg, rfl⟩
    change (X.presheaf.germ (emb.patch i).U x hxp).hom ((emb.patch i).substitution _) = 0
    rw [RingHom.mem_ker.mp hker, map_zero]
  -- Evaluate `1 ∈ Ideal.span (gs ++ qs)` at `x`
  have hne : n = (emb.patch i).n := henc.n_eq.symm.trans (rfl : emb.n = (emb.patch i).n)
  let φ_x : MvPolynomial (Fin n) K →+* X.Os x :=
    ((Pi.evalRingHom X.Os x).comp (emb.patch i).eval).comp
      (MvPolynomial.rename (Fin.cast hne)).toRingHom
  have h1_mem' : (1 : X.Os x) ∈ Ideal.span ((fun oc : OpenCert =>
      (emb.patch i).eval (oc.1.1.val α (emb.patch i).n) x) '' {oc | oc ∈ ci.2}) := by
    have hmap := Ideal.mem_map_of_mem φ_x h1_mem
    rw [map_one, Ideal.map_span] at hmap
    refine (Ideal.span_le.mpr ?_) hmap
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    change g ∈ gs ++ qs at hg
    rw [List.mem_append] at hg
    rcases hg with hg | hq'
    · have : φ_x (g.val α n) = 0 := by
        cases hne
        simpa [φ_x] using hev_gs g hg
      rw [this]
      exact Ideal.zero_mem _
    · obtain ⟨oc, hoc, hqc⟩ := List.mem_map.mp hq'
      refine Ideal.subset_span ⟨oc, hoc, ?_⟩
      cases hne
      simp [φ_x, hqc]
  -- Since `X.Os x` is a local ring and `1 ∈ Ideal.span S`, some element of `S` is not in `maximalIdeal`, hence a unit!
  by_contra! hnonunit
  have hle : Ideal.span ((fun oc : OpenCert =>
      (emb.patch i).eval (oc.1.1.val α (emb.patch i).n) x) '' {oc | oc ∈ ci.2}) ≤
      IsLocalRing.maximalIdeal (X.Os x) := by
    rw [Ideal.span_le]
    rintro _ ⟨oc, hoc, rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).mpr (hnonunit i hxp oc hoc)
  exact (IsLocalRing.maximalIdeal.isMaximal (X.Os x)).ne_top
    (Ideal.eq_top_of_isUnit_mem _ (hle h1_mem') isUnit_one)

/-! ## 4a. Local volume frames from `checkDiffRel` -/

/-- Local volume raw section for coordinate `t` on patch `P`. -/
def localVolRaw {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ sp K}
    (hsm : SmoothN π 1) (P : Patch π) (t : Fin P.n) : X.Raw :=
  fun y => hsm.cot.volume y (fun _ => cotangent.dx π y (P.eval (MvPolynomial.X t) y))

/-- `localVolRaw` is regular in `Geometry.canonical π` at every `x ∈ P.U`. -/
theorem regAt_localVolRaw {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ sp K}
    (hsm : SmoothN π 1) (P : Patch π) (t : Fin P.n) {x : X} (hx : x ∈ P.U) :
    (Geometry.canonical π).RegAt x (localVolRaw hsm P t) := by
  have hreg_z : X.RegAt x (P.eval (MvPolynomial.X t)) :=
    P.chart.reg_eval (MvPolynomial.X t) x hx
  have hreg_dx : (cotangent π).RegAt x (fun y => cotangent.dx π y (P.eval (MvPolynomial.X t) y)) :=
    cotangent.regAt_dx π hreg_z
  exact hsm.cot.regAt_volume (fun _ => hreg_dx)

/-- If `checkOpenCert` holds for `oc` on patch `i` and `q_l` is a unit at `x ∈ U_i`,
then `localVolRaw` is a unit in `X.Os x`. -/
theorem isUnit_localVolRaw_of_openCert {K : Type} [Field K] [NumberField K]
    {q : Coeff} {α : K} (hq : q.Represents α)
    {n d m : ℕ} {Fs : List Poly}
    {X : Scheme.{0}} (π : X ⟶ sp K) (hsm : SmoothN π 1)
    (emb : ProjectiveEmbedding π)
    (henc : CurveChartEncoding q α hq n Fs π emb)
    (i : Fin emb.n) (oc : OpenCert)
    (hoc : checkOpenCert (q, n) (d, m, i.val) Fs oc = true)
    {x : X} (hx : x ∈ (emb.patch i).U)
    (hunit_q : IsUnit ((emb.patch i).eval (oc.1.1.val α (emb.patch i).n) x)) :
    IsUnit (localVolRaw hsm (emb.patch i) ⟨oc.1.2.1, by
      have hoc' := hoc
      simp only [checkOpenCert, Bool.and_eq_true, decide_eq_true_eq] at hoc'
      exact (henc.n_eq ▸ hoc'.1.1.1.1.1.1.1.1.1 : oc.1.2.1 < emb.n)⟩ x) := by
  have hoc' := hoc
  simp only [checkOpenCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hoc'
  have htl : oc.1.2.1 < (emb.patch i).n :=
    (henc.n_eq ▸ hoc'.1.1.1.1.1.1.1.1.1 : oc.1.2.1 < emb.n)
  have hdiff := hoc'.1.1.1.1.1.1.2
  let φ_x : Γ(X, (emb.patch i).U) →+* X.Os x := (X.presheaf.germ (emb.patch i).U x hx).hom
  let ψ_x : MvPolynomial (Fin (emb.patch i).n) K →+* X.Os x :=
    φ_x.comp (emb.patch i).substitution
  let := (π.spOs x).toAlgebra
  have hψ_C : ∀ c : K, ψ_x (MvPolynomial.C c) = algebraMap K (X.Os x) c := by
    intro c
    have hcorr : ((emb.patch i).eval (MvPolynomial.C c)) x = ψ_x (MvPolynomial.C c) :=
      ((emb.patch i).corr_substitution (MvPolynomial.C c) x hx).symm
    rw [← hcorr]
    simp [Patch.eval, AChart.eval]
    rfl
  let ψ_alg : MvPolynomial (Fin (emb.patch i).n) K →ₐ[K] X.Os x :=
    { toRingHom := ψ_x, commutes' := hψ_C }
  have hgs : ∀ g ∈ chartGens q n i.val Fs,
      ψ_alg (g.val α (emb.patch i).n) = 0 := by
    intro g hg
    have hker : g.val α (emb.patch i).n ∈ RingHom.ker (emb.patch i).substitution := by
      rw [henc.ker_eq i]
      exact Ideal.subset_span ⟨g, by simpa [henc.n_eq] using hg, rfl⟩
    change φ_x ((emb.patch i).substitution (g.val α (emb.patch i).n)) = 0
    rw [RingHom.mem_ker.mp hker, map_zero]
  -- Map `Ω[X.Os x / K] →ₗ[X.Os x] cotangent π x`
  have hh : ∀ a : K, cotangent.dx π x (π.spOs x a) = 0 := by
    intro a
    have e := π.comp_spCoord (𝟙 _) a
    rw [Category.comp_id] at e
    rw [π.spOs_apply, e, π.rawMap_apply, cotangent.dx_rel]
  obtain ⟨u, hu⟩ := Diff.exists_ofKaehler (B := X.Os x) (A := K)
    (E := (cotangent.family π).diff.stalk x) hh
  -- `dx (ψ_x (X k)) ∈ span {dx (ψ_x (X_{tl}))}` for all `k`
  have hspan_X : ∀ k : Fin (emb.patch i).n,
      cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X k) x) ∈
        Submodule.span (X.Os x)
          {cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X ⟨oc.1.2.1, htl⟩) x)} := by
    intro k
    have hne : n = (emb.patch i).n := henc.n_eq.symm
    cases hne
    have hdk := hdiff k.val k.isLt
    have hsound := checkDiffRel_sound hq ψ_alg hgs hdk
    have hu_sound := congrArg u hsound
    rw [map_sum, map_zero] at hu_sound
    simp_rw [map_smul, hu] at hu_sound
    have hψ_eval : ∀ p, ψ_alg p = (emb.patch i).eval p x :=
      fun p => (emb.patch i).corr_substitution p x hx
    -- Pick out the `k`-th and `tl`-th terms
    have hq_pow : IsUnit (((emb.patch i).eval (oc.1.1.val α (emb.patch i).n) x) ^ oc.1.2.2.1) :=
      hunit_q.pow _
    have hrel : (((emb.patch i).eval (oc.1.1.val α (emb.patch i).n) x) ^ oc.1.2.2.1) •
          cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X k) x) =
        ((emb.patch i).eval ((oc.2.1.1.getD k.val []).val α (emb.patch i).n) x) •
          cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X ⟨oc.1.2.1, htl⟩) x) := by
      have hterm : ∀ a : Fin (emb.patch i).n,
          (ψ_alg (((List.range (emb.patch i).n).map fun a =>
              polyAdd q (emb.patch i).n (if a = k.val then polyPow q (emb.patch i).n oc.1.1 oc.1.2.2.1 else [])
                (if a = oc.1.2.1 then polyNeg (oc.2.1.1.getD k.val []) else [])).getD a.val [] |>.val α (emb.patch i).n)) •
              ((cotangent.family π).diff.stalk x).dx (ψ_alg (MvPolynomial.X a)) =
          (if a.val = k.val then
            (((emb.patch i).eval (oc.1.1.val α (emb.patch i).n) x) ^ oc.1.2.2.1) •
              cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X k) x)
           else 0) +
          (if a.val = oc.1.2.1 then
            -(((emb.patch i).eval ((oc.2.1.1.getD k.val []).val α (emb.patch i).n) x) •
              cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X ⟨oc.1.2.1, htl⟩) x))
           else 0) := by
        intro a
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range a.isLt]
        dsimp only [Option.map_some, Option.getD_some]
        rw [polyAdd_val hq, map_add, add_smul]
        have t1 : (ψ_alg ((if a.val = k.val then polyPow q (emb.patch i).n oc.1.1 oc.1.2.2.1 else []).val α (emb.patch i).n)) •
            ((cotangent.family π).diff.stalk x).dx (ψ_alg (MvPolynomial.X a)) =
          if a.val = k.val then
            (((emb.patch i).eval (oc.1.1.val α (emb.patch i).n) x) ^ oc.1.2.2.1) •
              cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X k) x)
          else 0 := by
          by_cases hak : a.val = k.val
          · have hak' : a = k := Fin.ext hak
            subst hak'
            simp only [↓reduceIte, polyPow_val hq, map_pow, hψ_eval]
            rfl
          · simp only [hak, ↓reduceIte]
            have h0 : Poly.val ([] : Poly) α (emb.patch i).n = 0 := rfl
            rw [h0, map_zero, zero_smul]
            rfl
        have t2 : (ψ_alg ((if a.val = oc.1.2.1 then polyNeg (oc.2.1.1.getD k.val []) else []).val α (emb.patch i).n)) •
            ((cotangent.family π).diff.stalk x).dx (ψ_alg (MvPolynomial.X a)) =
          if a.val = oc.1.2.1 then
            -(((emb.patch i).eval ((oc.2.1.1.getD k.val []).val α (emb.patch i).n) x) •
              cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X ⟨oc.1.2.1, htl⟩) x))
          else 0 := by
          by_cases hat : a.val = oc.1.2.1
          · simp only [hat, ↓reduceIte]
            rw [polyNeg_val]
            have ha_eq : a = ⟨oc.1.2.1, htl⟩ := Fin.ext hat
            rw [ha_eq]
            simp only [map_neg, hψ_eval]
            change (-(emb.patch i).eval ((oc.2.1.1.getD k.val []).val α (emb.patch i).n) x) •
                ((cotangent.family π).diff.stalk x).dx ((emb.patch i).eval (MvPolynomial.X ⟨oc.1.2.1, htl⟩) x) =
              -(((emb.patch i).eval ((oc.2.1.1.getD k.val []).val α (emb.patch i).n) x) •
                ((cotangent.family π).diff.stalk x).dx ((emb.patch i).eval (MvPolynomial.X ⟨oc.1.2.1, htl⟩) x))
            exact neg_smul _ _
          · simp only [hat, ↓reduceIte]
            have h0 : Poly.val ([] : Poly) α (emb.patch i).n = 0 := rfl
            rw [h0, map_zero, zero_smul]
            rfl
        rw [t1, t2]
        exact congrArg₂ (· + ·) (by split_ifs <;> rfl) (by split_ifs <;> rfl)
      have hs1 : (∑ a : Fin (emb.patch i).n, if a.val = k.val then
            (((emb.patch i).eval (oc.1.1.val α (emb.patch i).n) x) ^ oc.1.2.2.1) •
              cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X k) x)
            else 0) =
          (((emb.patch i).eval (oc.1.1.val α (emb.patch i).n) x) ^ oc.1.2.2.1) •
            cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X k) x) := by
        simp only [show ∀ a : Fin (emb.patch i).n, (a.val = k.val) ↔ (a = k) from fun a => Fin.ext_iff.symm]
        rw [Finset.sum_ite_eq' Finset.univ k]
        simp
      have hs2 : (∑ a : Fin (emb.patch i).n, if a.val = oc.1.2.1 then
            -(((emb.patch i).eval ((oc.2.1.1.getD k.val []).val α (emb.patch i).n) x) •
              cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X ⟨oc.1.2.1, htl⟩) x))
            else 0) =
          -(((emb.patch i).eval ((oc.2.1.1.getD k.val []).val α (emb.patch i).n) x) •
            cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X ⟨oc.1.2.1, htl⟩) x)) := by
        simp only [show ∀ a : Fin (emb.patch i).n, (a.val = oc.1.2.1) ↔ (a = (⟨oc.1.2.1, htl⟩ : Fin (emb.patch i).n)) from
          fun a => @Fin.ext_iff _ a ⟨oc.1.2.1, htl⟩ |>.symm]
        rw [Finset.sum_ite_eq' Finset.univ (⟨oc.1.2.1, htl⟩ : Fin (emb.patch i).n)]
        simp
      have hu_split : (∑ a : Fin (emb.patch i).n, if a.val = k.val then
            (((emb.patch i).eval (oc.1.1.val α (emb.patch i).n) x) ^ oc.1.2.2.1) •
              cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X k) x)
            else 0) +
          (∑ a : Fin (emb.patch i).n, if a.val = oc.1.2.1 then
            -(((emb.patch i).eval ((oc.2.1.1.getD k.val []).val α (emb.patch i).n) x) •
              cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X ⟨oc.1.2.1, htl⟩) x))
            else 0) = 0 := by
        rw [← Finset.sum_add_distrib]
        exact (Finset.sum_congr rfl fun a _ => (hterm a).symm).trans hu_sound
      rw [hs1, hs2, add_neg_eq_zero] at hu_split
      exact hu_split
    obtain ⟨uq, huq⟩ := hq_pow
    have hinv : cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X k) x) =
        (uq.inv * ((emb.patch i).eval ((oc.2.1.1.getD k.val []).val α (emb.patch i).n) x)) •
          cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X ⟨oc.1.2.1, htl⟩) x) := by
      rw [mul_smul, ← hrel, ← huq, ← mul_smul, uq.inv_val, one_smul]
    rw [hinv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  apply isUnit_volume_of_span hsm x
  rw [eq_top_iff]
  intro v _
  obtain ⟨z, hz⟩ := hsm.exists_chart x
  let b := cotangent.basis hz
  have hv_b : v = b.repr v 0 • cotangent.dx π x (z 0) := by
    have hsum := b.sum_repr v
    rw [Fin.sum_univ_one, cotangent.basis_apply hz 0] at hsum
    exact hsum.symm
  rw [hv_b]
  refine Submodule.smul_mem _ _ ?_
  -- Express `z 0` as `φ_x r / φ_x d` on affine `U_i`
  have haff : IsAffineOpen (emb.patch i).U := (emb.patch i).aff
  let : Algebra Γ(X, (emb.patch i).U) (X.Os x) := φ_x.toAlgebra
  have : IsLocalization (haff.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.Os x) :=
    haff.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨⟨r, d⟩, hrd⟩ := IsLocalization.surj
    (haff.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (z 0)
  have hd_unit : IsUnit (φ_x d.1) := IsLocalization.map_units (X.Os x) d
  have hdx_mul : ∀ a b : X.Os x,
      cotangent.dx π x (a * b) = a • cotangent.dx π x b + b • cotangent.dx π x a :=
    fun a b => ((cotangent.family π).diff.stalk x).dx_mul a b
  have hmul_dx : z 0 • cotangent.dx π x (φ_x d.1) + φ_x d.1 • cotangent.dx π x (z 0) =
      cotangent.dx π x (φ_x r) := by
    rw [← hdx_mul, show z 0 * φ_x d.1 = φ_x r from hrd]
  have hdx_in : ∀ s : Γ(X, (emb.patch i).U),
      cotangent.dx π x (φ_x s) ∈ Submodule.span (X.Os x)
        {cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X ⟨oc.1.2.1, htl⟩) x)} := by
    intro s
    obtain ⟨p, rfl⟩ := (emb.patch i).substitution_surjective s
    change cotangent.dx π x (ψ_alg p) ∈ _
    induction p using MvPolynomial.induction_on with
    | C c =>
      change cotangent.dx π x (ψ_x (MvPolynomial.C c)) ∈ _
      rw [hψ_C c, show algebraMap K (X.Os x) c = π.spOs x c from rfl, hh c]
      exact Submodule.zero_mem _
    | add p q hp hq =>
      rw [map_add, map_add]; exact Submodule.add_mem _ hp hq
    | mul_X p k hp =>
      rw [map_mul, hdx_mul]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ hp)
      have hkx : ψ_alg (MvPolynomial.X k) = (emb.patch i).eval (MvPolynomial.X k) x :=
        (emb.patch i).corr_substitution (MvPolynomial.X k) x hx
      rw [hkx]
      exact hspan_X k
  obtain ⟨ud, hud⟩ := hd_unit
  have hdz0 : φ_x d.1 • cotangent.dx π x (z 0) =
      cotangent.dx π x (φ_x r) - z 0 • cotangent.dx π x (φ_x d.1) :=
    eq_sub_of_add_eq' hmul_dx
  have hz0_eq : cotangent.dx π x (z 0) =
      ud.inv • (cotangent.dx π x (φ_x r) - z 0 • cotangent.dx π x (φ_x d.1)) := by
    rw [← hdz0, ← mul_smul, ← hud, ud.inv_val, one_smul]
  rw [hz0_eq]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hdx_in r) (Submodule.smul_mem _ _ (hdx_in d.1)))

/-! ## 4b. Projective coordinate sections on `X` -/

/-- The `i`-th homogeneous coordinate raw section on `X`. -/
def X_coord {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ sp K}
    (emb : ProjectiveEmbedding π) (i : Fin emb.n) : X.Raw :=
  emb.j.rawMap (PSpace.X (emb.index i))

/-- `X_coord emb i` is regular in `emb.j.lineMap (PSpace.O1 emb.ι)`. -/
theorem reg_X_coord {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ sp K}
    (emb : ProjectiveEmbedding π) (i : Fin emb.n) :
    (emb.j.lineMap (PSpace.O1 emb.ι)).Reg (X_coord emb i) :=
  (PSpace.reg_X (emb.index i)).pull emb.j

/-- `X_coord emb i x` is a unit iff `x ∈ (emb.patch i).U`. -/
theorem isUnit_X_coord_iff {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ sp K}
    (emb : ProjectiveEmbedding π) (i : Fin emb.n) (x : X) :
    IsUnit (X_coord emb i x) ↔ x ∈ (emb.patch i).U := by
  constructor
  · intro hu
    have hu' : IsUnit (PSpace.X (emb.index i) (emb.j x)) := isUnit_of_map_unit (emb.j.mapOs x) _ hu
    exact (PSpace.isUnit_X (emb.index i) (emb.j x)).mp hu'
  · intro hx
    exact ((PSpace.isUnit_X (emb.index i) (emb.j x)).mpr hx).map (emb.j.mapOs x)

/-- On `(emb.patch i).U`, `X_coord emb i x * (emb.patch i).eval (MvPolynomial.X j) x = X_coord emb j x`. -/
theorem X_coord_mul_ratio {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ sp K}
    (emb : ProjectiveEmbedding π) (i j : Fin emb.n) {x : X} (hx : x ∈ (emb.patch i).U) :
    X_coord emb i x * (emb.patch i).eval (MvPolynomial.X j) x = X_coord emb j x := by
  have hev : (emb.patch i).eval (MvPolynomial.X j) x =
      emb.j.mapOs x ((PSpace emb.ι).germOs _ (emb.j x) hx (PSpace.ratio (emb.index i) (emb.index j))) := by
    change (MvPolynomial.eval₂Hom π.spCoord (emb.patch i).z (MvPolynomial.X (⟨j.val, j.isLt⟩ : Fin (emb.patch i).n))) x = _
    rw [MvPolynomial.eval₂Hom_X']
    change emb.ratio i j x = _
    rw [ProjectiveEmbedding.ratio, Scheme.Hom.rawMap_apply]
    exact congrArg _ (Scheme.rawOf_apply (PSpace emb.ι) _ hx)
  rw [hev, X_coord, X_coord, Scheme.Hom.rawMap_apply, Scheme.Hom.rawMap_apply,
    ← map_mul, PSpace.X_mul_ratio (emb.index i) (emb.index j) (emb.j x) hx]

/-! ## 4c. Overlap gluing of local sections -/

open Classical in
/-- Local raw section on `(i, oc)` for a polynomial `p` of degree `d'`. -/
def localSecRaw {K : Type} [Field K] [NumberField K]
    (α : K) {X : Scheme.{0}} {π : X ⟶ sp K}
    (hsm : SmoothN π 1) (emb : ProjectiveEmbedding π)
    (i : Fin emb.n) (oc : OpenCert) (p : Poly) (d' : ℕ) : X.Raw :=
  fun x =>
    if _ : x ∈ (emb.patch i).U then
      if hq : IsUnit ((emb.patch i).eval (oc.1.1.val α (emb.patch i).n) x) then
        if htl : oc.1.2.1 < (emb.patch i).n then
          (emb.patch i).eval (p.val α (emb.patch i).n) x *
            (hq.unit.inv ^ oc.1.2.2.2) *
            localVolRaw hsm (emb.patch i) ⟨oc.1.2.1, htl⟩ x *
            (X_coord emb i x) ^ d'
        else 0
      else 0
    else 0

/-- Two local raw sections satisfying `canonGlueDiff` agree on their overlap. -/
theorem canonCert_glue_eq {K : Type} [Field K] [NumberField K]
    {q : Coeff} {α : K} (hq : q.Represents α)
    {n d m : ℕ} {Fs : List Poly}
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp K) (hsm : SmoothN π 1)
    (emb : ProjectiveEmbedding π)
    (henc : CurveChartEncoding q α hq n Fs π emb)
    (i j : Fin emb.n) (oci ocj : OpenCert) (pi pj : Poly) (d' : ℕ)
    (hoci : checkOpenCert (q, n) (d, m, i.val) Fs oci = true)
    (hocj : checkOpenCert (q, n) (d, m, j.val) Fs ocj = true)
    {gw : IdealWit}
    (hglue : checkIdealMem q n (chartGens q n i.val Fs)
      (canonGlueDiff q n (d', j.val, ocj.1.2.1, oci.1.2.2.1, oci.1.2.2.2, ocj.1.2.2.2)
        (oci.1.1, ocj.1.1, oci.2.1.1.getD ocj.1.2.1 [], oci.2.1.1.getD j.val [], pi, pj)) gw = true)
    {x : X}
    (hxi : x ∈ (emb.patch i).U) (hxj : x ∈ (emb.patch j).U)
    (hqi : IsUnit ((emb.patch i).eval (oci.1.1.val α (emb.patch i).n) x))
    (hqj : IsUnit ((emb.patch j).eval (ocj.1.1.val α (emb.patch j).n) x)) :
    localSecRaw α hsm emb i oci pi d' x = localSecRaw α hsm emb j ocj pj d' x := by
  have hoci' := hoci
  have hocj' := hocj
  simp only [checkOpenCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hoci' hocj'
  have hti : oci.1.2.1 < (emb.patch i).n :=
    (henc.n_eq ▸ hoci'.1.1.1.1.1.1.1.1.1 : oci.1.2.1 < emb.n)
  have htj : ocj.1.2.1 < (emb.patch j).n :=
    (henc.n_eq ▸ hocj'.1.1.1.1.1.1.1.1.1 : ocj.1.2.1 < emb.n)
  have htj_i : ocj.1.2.1 < (emb.patch i).n := by
    have : (emb.patch j).n = (emb.patch i).n := rfl
    exact this ▸ htj
  have hj_i : j.val < (emb.patch i).n := j.isLt
  simp only [localSecRaw, dite_eq_left hxi, dite_eq_left hxj, dite_eq_left hqi, dite_eq_left hqj,
    dite_eq_left hti, dite_eq_left htj]
  -- Abbreviations at `x`
  set qi_x := (emb.patch i).eval (oci.1.1.val α (emb.patch i).n) x
  set qj_x := (emb.patch j).eval (ocj.1.1.val α (emb.patch j).n) x
  set pi_x := (emb.patch i).eval (pi.val α (emb.patch i).n) x
  set pj_x := (emb.patch j).eval (pj.val α (emb.patch j).n) x
  set Zij := (emb.patch i).eval (MvPolynomial.X j) x
  set vol_i := localVolRaw hsm (emb.patch i) ⟨oci.1.2.1, hti⟩ x
  set vol_j := localVolRaw hsm (emb.patch j) ⟨ocj.1.2.1, htj⟩ x
  set Xi := X_coord emb i x
  set Xj := X_coord emb j x
  -- `Zij` is a unit because `X_coord emb i x * Zij = X_coord emb j x` and both `Xi, Xj` are units
  have hXi_unit : IsUnit Xi := (isUnit_X_coord_iff emb i x).mpr hxi
  have hXj_unit : IsUnit Xj := (isUnit_X_coord_iff emb j x).mpr hxj
  have hXij : Xi * Zij = Xj := X_coord_mul_ratio emb i j hxi
  have hZij_unit : IsUnit Zij := by
    have : Zij = hXi_unit.unit.inv * Xj := by
      calc Zij = hXi_unit.unit.inv * (↑hXi_unit.unit * Zij) := by
              rw [← mul_assoc, hXi_unit.unit.inv_val, one_mul]
        _ = hXi_unit.unit.inv * Xj := by rw [hXi_unit.unit_spec, hXij]
    rw [this]
    exact hXi_unit.unit⁻¹.isUnit.mul hXj_unit
  -- Coordinate change: `Zij * eval_j (X k) = eval_i (X k)`
  have hcoord_ch : ∀ k : Fin emb.n,
      Zij * (emb.patch j).eval (MvPolynomial.X k) x = (emb.patch i).eval (MvPolynomial.X k) x := by
    intro k
    apply hXi_unit.mul_left_cancel
    rw [← mul_assoc, hXij, X_coord_mul_ratio emb j k hxj, X_coord_mul_ratio emb i k hxi]
  -- Homogenization identities via `polyHomogAt_eval₂`
  let Dp := polyMaxDeg pj
  let Dq := polyMaxDeg ocj.1.1
  let Phom := polyHomogAt j.val Dp pj
  let Qhom := polyHomogAt j.val Dq ocj.1.1
  have hev_eq_i : ∀ p : MvPolynomial (Fin (emb.patch i).n) K,
      (emb.patch i).eval p x =
        MvPolynomial.eval₂Hom (π.spOs x) (fun k : Fin (emb.patch i).n => (emb.patch i).eval (MvPolynomial.X k) x) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      change (MvPolynomial.eval₂Hom π.spCoord (emb.patch i).z (MvPolynomial.C c)) x = _
      rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
      rfl
    | add p₁ p₂ h₁ h₂ =>
      change (MvPolynomial.eval₂Hom π.spCoord (emb.patch i).z (p₁ + p₂)) x = _
      rw [map_add, Pi.add_apply, map_add]
      exact congrArg₂ (· + ·) h₁ h₂
    | mul_X p₁ k h₁ =>
      change (MvPolynomial.eval₂Hom π.spCoord (emb.patch i).z (p₁ * MvPolynomial.X k)) x = _
      rw [map_mul, Pi.mul_apply, map_mul]
      refine congrArg₂ (· * ·) h₁ ?_
      rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      exact (congrFun (MvPolynomial.eval₂Hom_X' π.spCoord (emb.patch i).z k) x).symm
  have hev_eq_j : ∀ p : MvPolynomial (Fin (emb.patch j).n) K,
      (emb.patch j).eval p x =
        MvPolynomial.eval₂Hom (π.spOs x) (fun k : Fin (emb.patch j).n => (emb.patch j).eval (MvPolynomial.X k) x) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      change (MvPolynomial.eval₂Hom π.spCoord (emb.patch j).z (MvPolynomial.C c)) x = _
      rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
      rfl
    | add p₁ p₂ h₁ h₂ =>
      change (MvPolynomial.eval₂Hom π.spCoord (emb.patch j).z (p₁ + p₂)) x = _
      rw [map_add, Pi.add_apply, map_add]
      exact congrArg₂ (· + ·) h₁ h₂
    | mul_X p₁ k h₁ =>
      change (MvPolynomial.eval₂Hom π.spCoord (emb.patch j).z (p₁ * MvPolynomial.X k)) x = _
      rw [map_mul, Pi.mul_apply, map_mul]
      refine congrArg₂ (· * ·) h₁ ?_
      rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      exact (congrFun (MvPolynomial.eval₂Hom_X' π.spCoord (emb.patch j).z k) x).symm
  have hPhom : (emb.patch i).eval (Phom.val α (emb.patch i).n) x = Zij ^ Dp * pj_x := by
    change (emb.patch i).eval (Phom.val α (emb.patch i).n) x =
      Zij ^ Dp * (emb.patch j).eval (pj.val α (emb.patch j).n) x
    rw [hev_eq_i, hev_eq_j]
    exact polyHomogAt_eval₂ (π.spOs x) α j.isLt pj le_rfl
      (fun k => (emb.patch i).eval (MvPolynomial.X k) x)
      (fun k => (emb.patch j).eval (MvPolynomial.X k) x)
      (fun k => (hcoord_ch k).symm)
  have hQhom : (emb.patch i).eval (Qhom.val α (emb.patch i).n) x = Zij ^ Dq * qj_x := by
    change (emb.patch i).eval (Qhom.val α (emb.patch i).n) x =
      Zij ^ Dq * (emb.patch j).eval (ocj.1.1.val α (emb.patch j).n) x
    rw [hev_eq_i, hev_eq_j]
    exact polyHomogAt_eval₂ (π.spOs x) α j.isLt ocj.1.1 le_rfl
      (fun k => (emb.patch i).eval (MvPolynomial.X k) x)
      (fun k => (emb.patch j).eval (MvPolynomial.X k) x)
      (fun k => (hcoord_ch k).symm)
  -- Differential relation for `vol_j` in terms of `vol_i`
  have hvol_rel : (qi_x ^ oci.1.2.2.1 * Zij ^ 2) * vol_j =
      (Zij * (emb.patch i).eval ((oci.2.1.1.getD ocj.1.2.1 []).val α (emb.patch i).n) x -
        (emb.patch i).eval (MvPolynomial.X ⟨ocj.1.2.1, htj_i⟩) x *
          (emb.patch i).eval ((oci.2.1.1.getD j.val []).val α (emb.patch i).n) x) * vol_i := by
    -- Re-derive the `dx` relation from `hoci` at `k = t'` and `k = j`
    let φ_x : Γ(X, (emb.patch i).U) →+* X.Os x := (X.presheaf.germ (emb.patch i).U x hxi).hom
    let ψ_x : MvPolynomial (Fin (emb.patch i).n) K →+* X.Os x :=
      φ_x.comp (emb.patch i).substitution
    let := (π.spOs x).toAlgebra
    have hψ_C : ∀ c : K, ψ_x (MvPolynomial.C c) = algebraMap K (X.Os x) c := by
      intro c
      have hcorr : ((emb.patch i).eval (MvPolynomial.C c)) x = ψ_x (MvPolynomial.C c) :=
        ((emb.patch i).corr_substitution (MvPolynomial.C c) x hxi).symm
      rw [← hcorr]; simp [Patch.eval, AChart.eval]; rfl
    let ψ_alg : MvPolynomial (Fin (emb.patch i).n) K →ₐ[K] X.Os x :=
      { toRingHom := ψ_x, commutes' := hψ_C }
    have hgs : ∀ g ∈ chartGens q n i.val Fs, ψ_alg (g.val α (emb.patch i).n) = 0 := by
      intro g hg
      have hker : g.val α (emb.patch i).n ∈ RingHom.ker (emb.patch i).substitution := by
        rw [henc.ker_eq i]
        exact Ideal.subset_span ⟨g, by simpa [henc.n_eq] using hg, rfl⟩
      change φ_x ((emb.patch i).substitution (g.val α (emb.patch i).n)) = 0
      rw [RingHom.mem_ker.mp hker, map_zero]
    have hh : ∀ a : K, cotangent.dx π x (π.spOs x a) = 0 := by
      intro a
      have e := π.comp_spCoord (𝟙 _) a
      rw [Category.comp_id] at e
      rw [π.spOs_apply, e, π.rawMap_apply, cotangent.dx_rel]
    obtain ⟨u, hu⟩ := Diff.exists_ofKaehler (B := X.Os x) (A := K)
      (E := (cotangent.family π).diff.stalk x) hh
    have hψ_eval : ∀ p, ψ_alg p = (emb.patch i).eval p x :=
      fun p => (emb.patch i).corr_substitution p x hxi
    have hdx_eq : ∀ (k : Fin (emb.patch i).n),
        (qi_x ^ oci.1.2.2.1) • cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X k) x) =
        ((emb.patch i).eval ((oci.2.1.1.getD k.val []).val α (emb.patch i).n) x) •
          cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X ⟨oci.1.2.1, hti⟩) x) := by
      intro k
      have hne : n = (emb.patch i).n := henc.n_eq.symm
      cases hne
      have hdk := hoci'.1.1.1.1.1.1.2 k.val k.isLt
      have hu_sound := congrArg u (checkDiffRel_sound hq ψ_alg hgs hdk)
      rw [map_sum, map_zero] at hu_sound
      simp_rw [map_smul, hu] at hu_sound
      have hterm : ∀ a : Fin (emb.patch i).n,
          (ψ_alg (((List.range (emb.patch i).n).map fun a =>
              polyAdd q (emb.patch i).n (if a = k.val then polyPow q (emb.patch i).n oci.1.1 oci.1.2.2.1 else [])
                (if a = oci.1.2.1 then polyNeg (oci.2.1.1.getD k.val []) else [])).getD a.val [] |>.val α (emb.patch i).n)) •
              ((cotangent.family π).diff.stalk x).dx (ψ_alg (MvPolynomial.X a)) =
          (if a.val = k.val then
            (qi_x ^ oci.1.2.2.1) • cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X k) x)
           else 0) +
          (if a.val = oci.1.2.1 then
            -(((emb.patch i).eval ((oci.2.1.1.getD k.val []).val α (emb.patch i).n) x) •
              cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X ⟨oci.1.2.1, hti⟩) x))
           else 0) := by
        intro a
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range a.isLt]
        dsimp only [Option.map_some, Option.getD_some]
        rw [polyAdd_val hq, map_add, add_smul]
        have t1 : (ψ_alg ((if a.val = k.val then polyPow q (emb.patch i).n oci.1.1 oci.1.2.2.1 else []).val α (emb.patch i).n)) •
            ((cotangent.family π).diff.stalk x).dx (ψ_alg (MvPolynomial.X a)) =
          if a.val = k.val then
            (qi_x ^ oci.1.2.2.1) • cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X k) x)
          else 0 := by
          by_cases hak : a.val = k.val
          · have hak' : a = k := Fin.ext hak
            subst hak'
            simp only [↓reduceIte, polyPow_val hq, map_pow, hψ_eval]
            rfl
          · simp only [hak, ↓reduceIte]
            have h0 : Poly.val ([] : Poly) α (emb.patch i).n = 0 := rfl
            rw [h0, map_zero, zero_smul]
            rfl
        have t2 : (ψ_alg ((if a.val = oci.1.2.1 then polyNeg (oci.2.1.1.getD k.val []) else []).val α (emb.patch i).n)) •
            ((cotangent.family π).diff.stalk x).dx (ψ_alg (MvPolynomial.X a)) =
          if a.val = oci.1.2.1 then
            -(((emb.patch i).eval ((oci.2.1.1.getD k.val []).val α (emb.patch i).n) x) •
              cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X ⟨oci.1.2.1, hti⟩) x))
          else 0 := by
          by_cases hat : a.val = oci.1.2.1
          · simp only [hat, ↓reduceIte]
            rw [polyNeg_val]
            have ha_eq : a = ⟨oci.1.2.1, hti⟩ := Fin.ext hat
            rw [ha_eq]
            simp only [map_neg, hψ_eval]
            change (-(emb.patch i).eval ((oci.2.1.1.getD k.val []).val α (emb.patch i).n) x) •
                ((cotangent.family π).diff.stalk x).dx ((emb.patch i).eval (MvPolynomial.X ⟨oci.1.2.1, hti⟩) x) =
              -(((emb.patch i).eval ((oci.2.1.1.getD k.val []).val α (emb.patch i).n) x) •
                ((cotangent.family π).diff.stalk x).dx ((emb.patch i).eval (MvPolynomial.X ⟨oci.1.2.1, hti⟩) x))
            exact neg_smul _ _
          · simp only [hat, ↓reduceIte]
            have h0 : Poly.val ([] : Poly) α (emb.patch i).n = 0 := rfl
            rw [h0, map_zero, zero_smul]
            rfl
        rw [t1, t2]
        exact congrArg₂ (· + ·) (by split_ifs <;> rfl) (by split_ifs <;> rfl)
      have hs1 : (∑ a : Fin (emb.patch i).n, if a.val = k.val then
            (qi_x ^ oci.1.2.2.1) • cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X k) x) else 0) =
          (qi_x ^ oci.1.2.2.1) • cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X k) x) := by
        simp only [show ∀ a : Fin (emb.patch i).n, (a.val = k.val) ↔ (a = k) from fun a => Fin.ext_iff.symm]
        rw [Finset.sum_ite_eq' Finset.univ k]; simp
      have hs2 : (∑ a : Fin (emb.patch i).n, if a.val = oci.1.2.1 then
            -(((emb.patch i).eval ((oci.2.1.1.getD k.val []).val α (emb.patch i).n) x) •
              cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X ⟨oci.1.2.1, hti⟩) x)) else 0) =
          -(((emb.patch i).eval ((oci.2.1.1.getD k.val []).val α (emb.patch i).n) x) •
            cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X ⟨oci.1.2.1, hti⟩) x)) := by
        simp only [show ∀ a : Fin (emb.patch i).n, (a.val = oci.1.2.1) ↔ (a = (⟨oci.1.2.1, hti⟩ : Fin (emb.patch i).n)) from
          fun a => @Fin.ext_iff _ a ⟨oci.1.2.1, hti⟩ |>.symm]
        rw [Finset.sum_ite_eq' Finset.univ (⟨oci.1.2.1, hti⟩ : Fin (emb.patch i).n)]; simp
      have hu_split : (∑ a : Fin (emb.patch i).n, if a.val = k.val then
            (qi_x ^ oci.1.2.2.1) • cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X k) x) else 0) +
          (∑ a : Fin (emb.patch i).n, if a.val = oci.1.2.1 then
            -(((emb.patch i).eval ((oci.2.1.1.getD k.val []).val α (emb.patch i).n) x) •
              cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X ⟨oci.1.2.1, hti⟩) x)) else 0) = 0 := by
        rw [← Finset.sum_add_distrib]
        exact (Finset.sum_congr rfl fun a _ => (hterm a).symm).trans hu_sound
      rw [hs1, hs2, add_neg_eq_zero] at hu_split
      exact hu_split
    -- Leibniz rule on `Zij * eval_j (X t') = eval_i (X t')`
    have hdx_mul : ∀ a b : X.Os x,
        cotangent.dx π x (a * b) = a • cotangent.dx π x b + b • cotangent.dx π x a :=
      fun a b => ((cotangent.family π).diff.stalk x).dx_mul a b
    have hleib : Zij • cotangent.dx π x ((emb.patch j).eval (MvPolynomial.X ⟨ocj.1.2.1, htj⟩) x) +
        ((emb.patch j).eval (MvPolynomial.X ⟨ocj.1.2.1, htj⟩) x) •
          cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X j) x) =
        cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X ⟨ocj.1.2.1, htj_i⟩) x) := by
      rw [← hdx_mul]
      congr 1
      exact hcoord_ch ⟨ocj.1.2.1, htj⟩
    have hdx_j : (qi_x ^ oci.1.2.2.1 * Zij ^ 2) •
          cotangent.dx π x ((emb.patch j).eval (MvPolynomial.X ⟨ocj.1.2.1, htj⟩) x) =
        (Zij * (emb.patch i).eval ((oci.2.1.1.getD ocj.1.2.1 []).val α (emb.patch i).n) x -
          (emb.patch i).eval (MvPolynomial.X ⟨ocj.1.2.1, htj_i⟩) x *
            (emb.patch i).eval ((oci.2.1.1.getD j.val []).val α (emb.patch i).n) x) •
          cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X ⟨oci.1.2.1, hti⟩) x) := by
      have h1 := hdx_eq ⟨ocj.1.2.1, htj_i⟩
      have h2 := hdx_eq ⟨j.val, hj_i⟩
      have h2' : (qi_x ^ oci.1.2.2.1) • cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X j) x) =
          ((emb.patch i).eval ((oci.2.1.1.getD j.val []).val α (emb.patch i).n) x) •
            cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X ⟨oci.1.2.1, hti⟩) x) := h2
      have hleib_smul : (qi_x ^ oci.1.2.2.1 * Zij) •
          cotangent.dx π x ((emb.patch j).eval (MvPolynomial.X ⟨ocj.1.2.1, htj⟩) x) =
          (qi_x ^ oci.1.2.2.1) • cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X ⟨ocj.1.2.1, htj_i⟩) x) -
          ((emb.patch j).eval (MvPolynomial.X ⟨ocj.1.2.1, htj⟩) x) •
            ((qi_x ^ oci.1.2.2.1) • cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X j) x)) := by
        rw [mul_smul, eq_sub_of_add_eq hleib, smul_sub, smul_comm]
      calc (qi_x ^ oci.1.2.2.1 * Zij ^ 2) •
            cotangent.dx π x ((emb.patch j).eval (MvPolynomial.X ⟨ocj.1.2.1, htj⟩) x)
          = Zij • ((qi_x ^ oci.1.2.2.1 * Zij) •
              cotangent.dx π x ((emb.patch j).eval (MvPolynomial.X ⟨ocj.1.2.1, htj⟩) x)) := by
              rw [← mul_smul]; congr 1; ring
        _ = Zij • (((emb.patch i).eval ((oci.2.1.1.getD ocj.1.2.1 []).val α (emb.patch i).n) x) •
              cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X ⟨oci.1.2.1, hti⟩) x) -
              ((emb.patch j).eval (MvPolynomial.X ⟨ocj.1.2.1, htj⟩) x) •
              (((emb.patch i).eval ((oci.2.1.1.getD j.val []).val α (emb.patch i).n) x) •
                cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X ⟨oci.1.2.1, hti⟩) x))) := by
              rw [hleib_smul, h1, h2']
        _ = (Zij * (emb.patch i).eval ((oci.2.1.1.getD ocj.1.2.1 []).val α (emb.patch i).n) x -
              (Zij * (emb.patch j).eval (MvPolynomial.X ⟨ocj.1.2.1, htj⟩) x) *
                (emb.patch i).eval ((oci.2.1.1.getD j.val []).val α (emb.patch i).n) x) •
              cotangent.dx π x ((emb.patch i).eval (MvPolynomial.X ⟨oci.1.2.1, hti⟩) x) := by
              rw [smul_sub, ← mul_smul, ← mul_smul, ← mul_smul, ← sub_smul]
        _ = _ := by
              erw [hcoord_ch ⟨ocj.1.2.1, htj⟩]
              rfl
    -- Apply `hsm.cot.volume x`
    have hvol_smul : ∀ (c : X.Os x) (v : cotangent π x),
        hsm.cot.volume x (fun _ : Fin 1 => c • v) = c * hsm.cot.volume x (fun _ => v) := by
      intro c v
      have hupd : (fun _ : Fin 1 => c • v) = Function.update (fun _ : Fin 1 => v) 0 (c • v) := by
        funext a; fin_cases a; simp
      rw [hupd, (hsm.cot.volume x).map_update_smul]
      simp
    have happly := congrArg (fun v => hsm.cot.volume x (fun _ : Fin 1 => v)) hdx_j
    rw [hvol_smul, hvol_smul] at happly
    exact happly
  -- Now evaluate `canonGlueDiff` at `x`
  let φ_x : Γ(X, (emb.patch i).U) →+* X.Os x := (X.presheaf.germ (emb.patch i).U x hxi).hom
  let ψ_x : MvPolynomial (Fin (emb.patch i).n) K →+* X.Os x :=
    φ_x.comp (emb.patch i).substitution
  let := (π.spOs x).toAlgebra
  have hψ_C : ∀ c : K, ψ_x (MvPolynomial.C c) = algebraMap K (X.Os x) c := by
    intro c
    have hcorr : ((emb.patch i).eval (MvPolynomial.C c)) x = ψ_x (MvPolynomial.C c) :=
      ((emb.patch i).corr_substitution (MvPolynomial.C c) x hxi).symm
    rw [← hcorr]; simp [Patch.eval, AChart.eval]; rfl
  let ψ_alg : MvPolynomial (Fin (emb.patch i).n) K →ₐ[K] X.Os x :=
    { toRingHom := ψ_x, commutes' := hψ_C }
  have hgs : ∀ g ∈ chartGens q (emb.patch i).n i.val Fs, ψ_alg (g.val α (emb.patch i).n) = 0 := by
    intro g hg
    have hker : g.val α (emb.patch i).n ∈ RingHom.ker (emb.patch i).substitution := by
      rw [henc.ker_eq i]
      exact Ideal.subset_span ⟨g, hg, rfl⟩
    change φ_x ((emb.patch i).substitution (g.val α (emb.patch i).n)) = 0
    rw [RingHom.mem_ker.mp hker, map_zero]
  have hne : n = (emb.patch i).n := henc.n_eq.symm
  have hglue' : checkIdealMem q (emb.patch i).n (chartGens q (emb.patch i).n i.val Fs)
      (canonGlueDiff q (emb.patch i).n (d', j.val, ocj.1.2.1, oci.1.2.2.1, oci.1.2.2.2, ocj.1.2.2.2)
        (oci.1.1, ocj.1.1, oci.2.1.1.getD ocj.1.2.1 [], oci.2.1.1.getD j.val [], pi, pj)) gw = true := by
    cases hne; exact hglue
  have hgd_rad := checkIdealMem_sound hq hglue'
  have hgd0 : ψ_alg ((canonGlueDiff q (emb.patch i).n
      (d', j.val, ocj.1.2.1, oci.1.2.2.1, oci.1.2.2.2, ocj.1.2.2.2)
      (oci.1.1, ocj.1.1, oci.2.1.1.getD ocj.1.2.1 [], oci.2.1.1.getD j.val [], pi, pj)).val
      α (emb.patch i).n) = 0 := by
    obtain ⟨k, hk⟩ := hgd_rad
    have hker : ((canonGlueDiff q (emb.patch i).n
        (d', j.val, ocj.1.2.1, oci.1.2.2.1, oci.1.2.2.2, ocj.1.2.2.2)
        (oci.1.1, ocj.1.1, oci.2.1.1.getD ocj.1.2.1 [], oci.2.1.1.getD j.val [], pi, pj)).val
        α (emb.patch i).n) ^ k ∈ RingHom.ker ψ_alg :=
      Ideal.span_le.mpr (by rintro _ ⟨g, hg, rfl⟩; exact hgs g hg) hk
    have hk0 := RingHom.mem_ker.mp hker
    rw [map_pow] at hk0
    exact eq_zero_of_pow_eq_zero hk0
  have hψ_eval : ∀ p, ψ_alg p = (emb.patch i).eval p x :=
    fun p => (emb.patch i).corr_substitution p x hxi
  rw [hψ_eval] at hgd0
  have hdiff_eq : pi_x * qi_x ^ oci.1.2.2.1 * ((Zij ^ Dq * qj_x) ^ ocj.1.2.2.2) * Zij ^ (Dp + 3) =
      (Zij ^ Dp * pj_x) * qi_x ^ oci.1.2.2.2 *
        (Zij * (emb.patch i).eval ((oci.2.1.1.getD ocj.1.2.1 []).val α (emb.patch i).n) x -
          (emb.patch i).eval (MvPolynomial.X ⟨ocj.1.2.1, htj_i⟩) x *
            (emb.patch i).eval ((oci.2.1.1.getD j.val []).val α (emb.patch i).n) x) *
        Zij ^ (Dq * ocj.1.2.2.2 + d' + 1) := by
    unfold canonGlueDiff at hgd0
    simp only [polySub_val hq, polyMul_val hq, polyPow_val hq,
      polyVarPow_val (n := (emb.patch i).n) α j.isLt,
      polyVar_val (n := (emb.patch i).n) α j.isLt,
      polyVar_val (n := (emb.patch i).n) α htj_i,
      map_sub, map_mul, map_pow, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] at hgd0
    rw [sub_eq_zero] at hgd0
    rw [hPhom, hQhom] at hgd0
    dsimp only [pi_x, qi_x]
    calc (emb.patch i).eval (pi.val α (emb.patch i).n) x *
            (emb.patch i).eval (oci.1.1.val α (emb.patch i).n) x ^ oci.1.2.2.1 *
            (Zij ^ Dq * qj_x) ^ ocj.1.2.2.2 * Zij ^ (Dp + 3)
        = (emb.patch i).eval (pi.val α (emb.patch i).n) x *
            (emb.patch i).eval (oci.1.1.val α (emb.patch i).n) x ^ oci.1.2.2.1 *
            ((Zij ^ Dq * qj_x) ^ ocj.1.2.2.2 * Zij ^ (Dp + 3)) := by ring
      _ = (Zij ^ Dp * pj_x) * (emb.patch i).eval (oci.1.1.val α (emb.patch i).n) x ^ oci.1.2.2.2 *
            ((Zij * (emb.patch i).eval ((oci.2.1.1.getD ocj.1.2.1 []).val α (emb.patch i).n) x -
              (emb.patch i).eval (MvPolynomial.X ⟨ocj.1.2.1, htj_i⟩) x *
                (emb.patch i).eval ((oci.2.1.1.getD j.val []).val α (emb.patch i).n) x) *
            Zij ^ (Dq * ocj.1.2.2.2 + d' + 1)) := hgd0
      _ = _ := by ring
  -- Cancel the unit `qi_x ^ e_i * qi_x ^ r_i * (Zij ^ Dq * qj_x) ^ r_j * Zij ^ (Dp + 3)`
  have hU_unit : IsUnit (qi_x ^ oci.1.2.2.1 * qi_x ^ oci.1.2.2.2 *
      (Zij ^ Dq * qj_x) ^ ocj.1.2.2.2 * Zij ^ (Dp + 3)) :=
    (((hqi.pow _).mul (hqi.pow _)).mul (((hZij_unit.pow _).mul hqj).pow _)).mul (hZij_unit.pow _)
  have hqi_inv : (qi_x * hqi.unit.inv) ^ oci.1.2.2.2 = 1 := by
    rw [show qi_x * hqi.unit.inv = 1 from
      (congrArg (· * hqi.unit.inv) hqi.unit_spec.symm).trans hqi.unit.val_inv, one_pow]
  have hqj_inv : (qj_x * hqj.unit.inv) ^ ocj.1.2.2.2 = 1 := by
    rw [show qj_x * hqj.unit.inv = 1 from
      (congrArg (· * hqj.unit.inv) hqj.unit_spec.symm).trans hqj.unit.val_inv, one_pow]
  apply hU_unit.mul_left_cancel
  calc (qi_x ^ oci.1.2.2.1 * qi_x ^ oci.1.2.2.2 * (Zij ^ Dq * qj_x) ^ ocj.1.2.2.2 * Zij ^ (Dp + 3)) *
        (pi_x * hqi.unit.inv ^ oci.1.2.2.2 * vol_i * Xi ^ d')
      = (pi_x * qi_x ^ oci.1.2.2.1 * (Zij ^ Dq * qj_x) ^ ocj.1.2.2.2 * Zij ^ (Dp + 3)) *
          ((qi_x * hqi.unit.inv) ^ oci.1.2.2.2) * vol_i * Xi ^ d' := by ring
    _ = ((Zij ^ Dp * pj_x) * qi_x ^ oci.1.2.2.2 *
          (Zij * (emb.patch i).eval ((oci.2.1.1.getD ocj.1.2.1 []).val α (emb.patch i).n) x -
            (emb.patch i).eval (MvPolynomial.X ⟨ocj.1.2.1, htj_i⟩) x *
              (emb.patch i).eval ((oci.2.1.1.getD j.val []).val α (emb.patch i).n) x) *
          Zij ^ (Dq * ocj.1.2.2.2 + d' + 1)) * 1 * vol_i * Xi ^ d' := by
          rw [hdiff_eq, hqi_inv]
    _ = pj_x * (qi_x ^ oci.1.2.2.2 * Zij ^ (Dq * ocj.1.2.2.2 + Dp + d' + 1)) *
          ((Zij * (emb.patch i).eval ((oci.2.1.1.getD ocj.1.2.1 []).val α (emb.patch i).n) x -
            (emb.patch i).eval (MvPolynomial.X ⟨ocj.1.2.1, htj_i⟩) x *
              (emb.patch i).eval ((oci.2.1.1.getD j.val []).val α (emb.patch i).n) x) * vol_i) * Xi ^ d' := by
          ring
    _ = pj_x * (qi_x ^ oci.1.2.2.2 * Zij ^ (Dq * ocj.1.2.2.2 + Dp + d' + 1)) *
          ((qi_x ^ oci.1.2.2.1 * Zij ^ 2) * vol_j) * Xi ^ d' := by rw [← hvol_rel]
    _ = (qi_x ^ oci.1.2.2.1 * qi_x ^ oci.1.2.2.2 * (Zij ^ Dq * qj_x) ^ ocj.1.2.2.2 * Zij ^ (Dp + 3)) *
          (pj_x * hqj.unit.inv ^ ocj.1.2.2.2 * vol_j * Xj ^ d') := by
          rw [← hXij]
          calc pj_x * (qi_x ^ oci.1.2.2.2 * Zij ^ (Dq * ocj.1.2.2.2 + Dp + d' + 1)) *
                ((qi_x ^ oci.1.2.2.1 * Zij ^ 2) * vol_j) * Xi ^ d'
              = pj_x * (qi_x ^ oci.1.2.2.1 * qi_x ^ oci.1.2.2.2 *
                  Zij ^ (Dq * ocj.1.2.2.2) * Zij ^ (Dp + 3)) *
                  1 * vol_j * (Xi * Zij) ^ d' := by
                  rw [mul_pow]; ring
            _ = _ := by
                  rw [← hqj_inv, mul_pow, mul_pow]
                  ring

/-! ## 4d. Global gluing and `canonCert_sound` -/

private noncomputable def monVal'' {K : Type} [Field K] (n : ℕ) (m : List ℕ) : MvPolynomial (Fin n) K :=
  (m.map fun i => if h : i < n then MvPolynomial.X ⟨i, h⟩ else 0).prod

private theorem polyVal_nil'' {K : Type} [Field K] (α : K) (n : ℕ) :
    Poly.val ([] : Poly) α n = 0 := rfl

private theorem polyVal_cons'' {K : Type} [Field K] (z : List ℕ × Coeff) (p : Poly) (α : K) (n : ℕ) :
    Poly.val (z :: p) α n = MvPolynomial.C (Coeff.eval z.2 α) * monVal'' n z.1 + Poly.val p α n := rfl

private theorem monVal''_cons {K : Type} [Field K] (n i : ℕ) (m : List ℕ) :
    monVal'' (K := K) n (i :: m) =
      (if h : i < n then MvPolynomial.X ⟨i, h⟩ else 0) * monVal'' n m := by
  simp [monVal'']

private lemma coeffEval_map_alg {K F : Type} [Field K] [Field F] [Algebra K F]
    (c : Coeff) (α : K) :
    Coeff.eval c (algebraMap K F α) = algebraMap K F (Coeff.eval c α) := by
  induction c with
  | nil => simp [Coeff.eval]
  | cons r rs ih =>
    change (r.1 : F) / (r.2 : F) + algebraMap K F α * Coeff.eval rs (algebraMap K F α) =
      algebraMap K F ((r.1 : K) / (r.2 : K) + α * Coeff.eval rs α)
    rw [ih, map_add, map_div₀, map_intCast, map_natCast, map_mul]

lemma poly_eval_eq_patch_eval {K F : Type} [Field K] [Field F] [Algebra K F]
    {X : Scheme.{0}} {π : X ⟶ sp K} (P : Patch π) (α : K)
    (y : X.pt F) (hπ : π.pt y = Sp.pt (algebraMap K F))
    (p : Poly) :
    Poly.eval p (algebraMap K F α) (P.coord y) =
      y.eval (P.eval (p.val α P.n)) := by
  induction p with
  | nil =>
    simp [Poly.eval, polyVal_nil'', map_zero]
  | cons t ts ih =>
    rw [Poly.eval, List.map_cons, List.sum_cons]
    change t.2.eval (algebraMap K F α) * (t.1.map (fun i => (P.coord y)[i]?.getD 0)).prod +
      Poly.eval ts (algebraMap K F α) (P.coord y) = _
    rw [ih]
    rw [polyVal_cons'', map_add, map_add, map_mul, map_mul]
    congr 1
    rw [show P.eval (MvPolynomial.C (Coeff.eval t.2 α)) = π.spCoord (Coeff.eval t.2 α) from
      MvPolynomial.eval₂Hom_C _ _ _]
    rw [π.eval_spCoord, hπ, Sp.toRingHom_pt]
    rw [coeffEval_map_alg]
    congr 1
    rcases t with ⟨m, c⟩
    dsimp only
    clear ih
    induction m with
    | nil => simp [monVal'']
    | cons k ks ihk =>
      rw [List.map_cons, List.prod_cons, monVal''_cons, map_mul, map_mul, ihk]
      congr 1
      by_cases hk : k < P.n
      · simp [Patch.coord, hk, Patch.ev, AChart.ev, Patch.eval, AChart.eval,
          MvPolynomial.eval₂Hom_X']
      · simp [Patch.coord, hk, Patch.eval, AChart.eval]

/-- Raw glued section on `X` from a `CanonCert`. -/
def gluedRaw {K : Type} [Field K] [NumberField K]
    {q : Coeff} {α : K} (hq : q.Represents α)
    {n : ℕ} {Fs : List Poly}
    {X : Scheme.{0}} (π : X ⟶ sp K) (hsm : SmoothN π 1)
    (emb : ProjectiveEmbedding π)
    (henc : CurveChartEncoding q α hq n Fs π emb)
    {cert : CanonCert} (hcert : checkCanonCert q n Fs cert = true)
    (p_at : ℕ → OpenCert → Poly) (d' : ℕ) : X.Raw :=
  fun x =>
    let hex := canonCert_cover_mem hq π emb henc hcert x
    let i := Classical.choose hex
    let oc := Classical.choose (Classical.choose_spec hex).2
    localSecRaw α hsm emb i oc (p_at i.val oc) d' x

/-- On any `(i, oc)` in `cert`, `gluedRaw` equals `localSecRaw`. -/
theorem gluedRaw_eq {K : Type} [Field K] [NumberField K]
    {q : Coeff} {α : K} (hq : q.Represents α)
    {n : ℕ} {Fs : List Poly}
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp K) (hsm : SmoothN π 1)
    (emb : ProjectiveEmbedding π)
    (henc : CurveChartEncoding q α hq n Fs π emb)
    {cert : CanonCert}
    (hcert : checkCanonCert q n Fs cert = true)
    (p_at : ℕ → OpenCert → Poly) (d' : ℕ)
    (hglue_at : ∀ (i j : Fin emb.n) (l l' : ℕ)
      (_hl : l < (cert.2.1.getD i.val ((0, []), [])).2.length)
      (_hl' : l' < (cert.2.1.getD j.val ((0, []), [])).2.length),
      let oci := (cert.2.1.getD i.val ((0, []), [])).2.getD l (([], 0, 0, 0), ([], []), ([], []), ([], (0, [])))
      let ocj := (cert.2.1.getD j.val ((0, []), [])).2.getD l' (([], 0, 0, 0), ([], []), ([], []), ([], (0, [])))
      ∃ gw : IdealWit, checkIdealMem q n (chartGens q n i.val Fs)
        (canonGlueDiff q n (d', j.val, ocj.1.2.1, oci.1.2.2.1, oci.1.2.2.2, ocj.1.2.2.2)
          (oci.1.1, ocj.1.1, oci.2.1.1.getD ocj.1.2.1 [], oci.2.1.1.getD j.val [],
            p_at i.val oci, p_at j.val ocj)) gw = true)
    {x : X} (i : Fin emb.n) (hx : x ∈ (emb.patch i).U)
    {oc : OpenCert} (hoc_mem : oc ∈ (cert.2.1.getD i.val ((0, []), [])).2)
    (hqi : IsUnit ((emb.patch i).eval (oc.1.1.val α (emb.patch i).n) x)) :
    gluedRaw hq π hsm emb henc hcert p_at d' x =
      localSecRaw α hsm emb i oc (p_at i.val oc) d' x := by
  have hcert' := hcert
  simp only [checkCanonCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hcert'
  have hci_all := hcert'.2
  let hex := canonCert_cover_mem hq π emb henc hcert x
  let i0 := Classical.choose hex
  have hx0 : x ∈ (emb.patch i0).U := (Classical.choose_spec hex).1
  let oc0 := Classical.choose (Classical.choose_spec hex).2
  have hoc0_mem : oc0 ∈ (cert.2.1.getD i0.val ((0, []), [])).2 :=
    (Classical.choose_spec (Classical.choose_spec hex).2).1
  have hq0 : IsUnit ((emb.patch i0).eval (oc0.1.1.val α (emb.patch i0).n) x) :=
    (Classical.choose_spec (Classical.choose_spec hex).2).2
  have hne : emb.n = n := henc.n_eq
  have hi0_n : i0.val < n := hne ▸ i0.isLt
  have hi_n : i.val < n := hne ▸ i.isLt
  have hopen0 : checkOpenCert (q, n) (cert.1.1, cert.1.2, i0.val) Fs oc0 = true :=
    (hci_all i0.val hi0_n).1.2 oc0 hoc0_mem
  have hopen : checkOpenCert (q, n) (cert.1.1, cert.1.2, i.val) Fs oc = true :=
    (hci_all i.val hi_n).1.2 oc hoc_mem
  obtain ⟨l0, hl0, rfl_oc0⟩ := List.getElem_of_mem hoc0_mem
  obtain ⟨l, hl, rfl_oc⟩ := List.getElem_of_mem hoc_mem
  obtain ⟨gw, hgw⟩ := hglue_at i0 i l0 l hl0 hl
  have hoc0_eq : (cert.2.1.getD i0.val ((0, []), [])).2.getD l0
      (([], 0, 0, 0), ([], []), ([], []), ([], (0, []))) = oc0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl0]; exact rfl_oc0
  have hoc_eq : (cert.2.1.getD i.val ((0, []), [])).2.getD l
      (([], 0, 0, 0), ([], []), ([], []), ([], (0, []))) = oc := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact rfl_oc
  rw [hoc0_eq, hoc_eq] at hgw
  exact canonCert_glue_eq hq π hsm emb henc i0 i oc0 oc (p_at i0.val oc0) (p_at i.val oc) d'
    hopen0 hopen hgw hx0 hx hq0 hqi

/-- Regularity of `gluedRaw` in `Geometry.canonical π * (emb.j.lineMap (PSpace.O1 emb.ι)) ^ d'`. -/
theorem reg_gluedRaw {K : Type} [Field K] [NumberField K]
    {q : Coeff} {α : K} (hq : q.Represents α)
    {n : ℕ} {Fs : List Poly}
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp K) (hsm : SmoothN π 1)
    (emb : ProjectiveEmbedding π)
    (henc : CurveChartEncoding q α hq n Fs π emb)
    {cert : CanonCert}
    (hcert : checkCanonCert q n Fs cert = true)
    (p_at : ℕ → OpenCert → Poly) (d' : ℕ)
    (hglue_at : ∀ (i j : Fin emb.n) (l l' : ℕ)
      (_hl : l < (cert.2.1.getD i.val ((0, []), [])).2.length)
      (_hl' : l' < (cert.2.1.getD j.val ((0, []), [])).2.length),
      let oci := (cert.2.1.getD i.val ((0, []), [])).2.getD l (([], 0, 0, 0), ([], []), ([], []), ([], (0, [])))
      let ocj := (cert.2.1.getD j.val ((0, []), [])).2.getD l' (([], 0, 0, 0), ([], []), ([], []), ([], (0, [])))
      ∃ gw : IdealWit, checkIdealMem q n (chartGens q n i.val Fs)
        (canonGlueDiff q n (d', j.val, ocj.1.2.1, oci.1.2.2.1, oci.1.2.2.2, ocj.1.2.2.2)
          (oci.1.1, ocj.1.1, oci.2.1.1.getD ocj.1.2.1 [], oci.2.1.1.getD j.val [],
            p_at i.val oci, p_at j.val ocj)) gw = true) :
    (Geometry.canonical π * (emb.j.lineMap (PSpace.O1 emb.ι)) ^ d').Reg
      (gluedRaw hq π hsm emb henc hcert p_at d') := by
  intro x
  obtain ⟨i, hx, oc, hoc_mem, hqi⟩ := canonCert_cover_mem hq π emb henc hcert x
  have hcert' := hcert
  simp only [checkCanonCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hcert'
  have htl : oc.1.2.1 < (emb.patch i).n := by
    have hopen := (hcert'.2 i.val (henc.n_eq ▸ i.isLt)).1.2 oc hoc_mem
    simp only [checkOpenCert, Bool.and_eq_true, decide_eq_true_eq] at hopen
    exact (henc.n_eq ▸ hopen.1.1.1.1.1.1.1.1.1 : oc.1.2.1 < emb.n)
  have hreg_q : X.RegAt x ((emb.patch i).eval (oc.1.1.val α (emb.patch i).n)) :=
    (emb.patch i).chart.reg_eval _ x hx
  obtain ⟨qinv, hqinv_reg, hqinv_mul⟩ := hreg_q.exists_inv hqi
  have hreg_p : X.RegAt x ((emb.patch i).eval ((p_at i.val oc).val α (emb.patch i).n)) :=
    (emb.patch i).chart.reg_eval _ x hx
  have hreg_vol : (Geometry.canonical π).RegAt x (localVolRaw hsm (emb.patch i) ⟨oc.1.2.1, htl⟩) :=
    regAt_localVolRaw hsm (emb.patch i) ⟨oc.1.2.1, htl⟩ hx
  have hreg_X : ((emb.j.lineMap (PSpace.O1 emb.ι)) ^ d').RegAt x ((X_coord emb i) ^ d') :=
    ((reg_X_coord emb i) x).pow d'
  have hreg_loc : (Geometry.canonical π * (emb.j.lineMap (PSpace.O1 emb.ι)) ^ d').RegAt x
      (fun y => (emb.patch i).eval ((p_at i.val oc).val α (emb.patch i).n) y *
        (qinv y ^ oc.1.2.2.2) *
        localVolRaw hsm (emb.patch i) ⟨oc.1.2.1, htl⟩ y *
        (X_coord emb i y) ^ d') :=
    (hreg_vol.left_mul' (hreg_p.mul ((X.regAtSubring x).pow_mem hqinv_reg _))).mul hreg_X
  refine hreg_loc.congr ?_
  filter_upwards [(emb.patch i).U.isOpen.mem_nhds hx, hqinv_mul] with y hy hmul
  have hqy : IsUnit ((emb.patch i).eval (oc.1.1.val α (emb.patch i).n) y) :=
    isUnit_iff_exists_inv.mpr ⟨qinv y, hmul⟩
  rw [gluedRaw_eq hq π hsm emb henc hcert p_at d' hglue_at i hy hoc_mem hqy]
  have hy' : y ∈ (emb.patch i).U := hy
  simp only [localSecRaw, hy', hqy, htl, ↓reduceDIte]
  have hinv_eq : hqy.unit.inv = qinv y := by
    apply hqy.mul_left_cancel
    rw [hmul]
    exact (congrArg (· * hqy.unit.inv) hqy.unit_spec.symm).trans hqy.unit.val_inv
  rw [hinv_eq]

/-- Soundness of `CanonCert`: a valid certificate induces a height presentation `P_canon`
of `ω_X` realizing `certHeightCodeAt` on every standard chart, with `0 ≤ P_canon.height y`
outside `V(s₀)`. -/
theorem canonCert_sound {K : Type} [Field K] [NumberField K]
    {q : Coeff} {α : K} (hq : q.Represents α)
    {n : ℕ} {Fs : List Poly}
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp K) [IsProper π]
    (hsm : SmoothN π 1) (emb : ProjectiveEmbedding π)
    (henc : CurveChartEncoding q α hq n Fs π emb)
    (cert : CanonCert) (hcert : checkCanonCert q n Fs cert = true) :
    ∃ P_canon : Presentation (pb (𝟙 X) (FixedRank.logCanonicalBundle π (emptyDivisor X))),
      (∀ i : Fin emb.n, P_canon.Realizes (𝟙 X) (emb.patch i) α (certHeightCodeAt n cert i.val)) ∧
      (∀ {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [Algebra K F]
        (y : X.pt F), π.pt y = Sp.pt (algebraMap K F) →
        (∃ (i : Fin emb.n) (oc : OpenCert),
          oc ∈ (cert.2.1.getD i.val ((0, []), [])).2 ∧
          y.support ∈ (emb.patch i).U ∧
          y.eval ((emb.patch i).eval (oc.1.1.val α (emb.patch i).n)) ≠ 0 ∧
          y.eval ((emb.patch i).eval (oc.2.2.1.1.val α (emb.patch i).n)) ≠ 0) →
        0 ≤ P_canon.height y) := by
  have hcert' := hcert
  simp only [checkCanonCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hcert'
  have hne : emb.n = n := henc.n_eq
  let d := cert.1.1
  let m := cert.1.2
  let L_X : X.Line := Geometry.canonical π
  let O1_X : X.Line := emb.j.lineMap (PSpace.O1 emb.ι)
  let L_pos : X.Modules := Geometry.Bridge.sheaf (L_X * O1_X ^ d)
  let L_neg : X.Modules := Geometry.Bridge.sheaf (O1_X ^ d)
  let e_pos : L_pos ≅ Geometry.Bridge.sheaf (L_X * O1_X ^ d) := Iso.refl _
  let e_neg : L_neg ≅ Geometry.Bridge.sheaf (O1_X ^ d) := Iso.refl _
  have hglue_ps : ∀ (r : ℕ) (i j : Fin emb.n) (l l' : ℕ)
      (_hl : l < (cert.2.1.getD i.val ((0, []), [])).2.length)
      (_hl' : l' < (cert.2.1.getD j.val ((0, []), [])).2.length),
      let oci := (cert.2.1.getD i.val ((0, []), [])).2.getD l (([], 0, 0, 0), ([], []), ([], []), ([], (0, [])))
      let ocj := (cert.2.1.getD j.val ((0, []), [])).2.getD l' (([], 0, 0, 0), ([], []), ([], []), ([], (0, [])))
      r < m →
      ∃ gw : IdealWit, checkIdealMem q n (chartGens q n i.val Fs)
        (canonGlueDiff q n (d, j.val, ocj.1.2.1, oci.1.2.2.1, oci.1.2.2.2, ocj.1.2.2.2)
          (oci.1.1, ocj.1.1, oci.2.1.1.getD ocj.1.2.1 [], oci.2.1.1.getD j.val [],
            oci.2.2.2.1.getD r [], ocj.2.2.2.1.getD r [])) gw = true := by
    intro r i j l l' hl hl' oci ocj hr
    have hi_n : i.val < n := hne ▸ i.isLt
    have hj_n : j.val < n := hne ▸ j.isLt
    have hgi := (hcert'.2 i.val hi_n).2
    have hgil := hgi.2 l hl
    have hgilj := hgil.2 j.val hj_n
    have hg := hgilj.2 l' hl'
    exact ⟨_, hg.2 r hr⟩
  let ps_raw : Fin m → X.Raw := fun r =>
    gluedRaw hq π hsm emb henc hcert (fun _ oc => oc.2.2.2.1.getD r.val []) d
  have hps_reg : ∀ r : Fin m, (L_X * O1_X ^ d).Reg (ps_raw r) := fun r =>
    reg_gluedRaw hq π hsm emb henc hcert (fun _ oc => oc.2.2.2.1.getD r.val []) d
      (fun i j l l' hl hl' => hglue_ps r.val i j l l' hl hl' r.isLt)
  have hps_lift : ∀ r : Fin m, ∃ s : Γ(L_pos, ⊤), Comparison.raw e_pos s = ps_raw r :=
    fun r => Comparison.lift_global e_pos (hps_reg r)
  let s_pos : Fin m → Γ(L_pos, ⊤) := fun r => Classical.choose (hps_lift r)
  have hs_pos : ∀ r : Fin m, Comparison.raw e_pos (s_pos r) = ps_raw r :=
    fun r => Classical.choose_spec (hps_lift r)
  have hgen_pos : ∀ x : X, ∃ r : Fin m, Generates L_pos (s_pos r) x trivial := by
    intro x
    obtain ⟨i, hx, oc, hoc_mem, hqi⟩ := canonCert_cover_mem hq π emb henc hcert x
    have hi_n : i.val < n := hne ▸ i.isLt
    have hopen := (hcert'.2 i.val hi_n).1.2 oc hoc_mem
    have hopen' := hopen
    simp only [checkOpenCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hopen'
    have htl : oc.1.2.1 < (emb.patch i).n := (hne ▸ hopen'.1.1.1.1.1.1.1.1.1 : oc.1.2.1 < emb.n)
    have hpsl_len : oc.2.2.2.1.length = m := hopen'.1.1.1.2
    have hgenWit := hopen'.2
    let φ_x : Γ(X, (emb.patch i).U) →+* X.Os x := (X.presheaf.germ (emb.patch i).U x hx).hom
    let ψ_x : MvPolynomial (Fin (emb.patch i).n) K →+* X.Os x :=
      φ_x.comp (emb.patch i).substitution
    let := (π.spOs x).toAlgebra
    have hψ_C : ∀ c : K, ψ_x (MvPolynomial.C c) = algebraMap K (X.Os x) c := by
      intro c
      have hcorr : ((emb.patch i).eval (MvPolynomial.C c)) x = ψ_x (MvPolynomial.C c) :=
        ((emb.patch i).corr_substitution (MvPolynomial.C c) x hx).symm
      rw [← hcorr]; simp [Patch.eval, AChart.eval]; rfl
    let ψ_alg : MvPolynomial (Fin (emb.patch i).n) K →ₐ[K] X.Os x :=
      { toRingHom := ψ_x, commutes' := hψ_C }
    have hψ_eval : ∀ p, ψ_alg p = (emb.patch i).eval p x :=
      fun p => (emb.patch i).corr_substitution p x hx
    have hgenWit' : checkIdealMem q (emb.patch i).n
        (chartGens q (emb.patch i).n i.val Fs ++ oc.2.2.2.1) oc.1.1 oc.2.2.2.2 = true := by
      have hne' : n = (emb.patch i).n := hne.symm
      cases hne'; exact hgenWit
    have hrad := checkIdealMem_sound hq hgenWit'
    obtain ⟨k_rad, hk_rad⟩ := hrad
    have hspan_rad : ((emb.patch i).eval (oc.1.1.val α (emb.patch i).n) x) ^ k_rad ∈
        Ideal.span ((fun p : Poly => (emb.patch i).eval (p.val α (emb.patch i).n) x) '' {p | p ∈ oc.2.2.2.1}) := by
      have himg : Ideal.map ψ_alg (Ideal.span ((fun g : Poly => g.val α (emb.patch i).n) ''
          {g | g ∈ chartGens q (emb.patch i).n i.val Fs ++ oc.2.2.2.1})) ≤
          Ideal.span ((fun p : Poly => (emb.patch i).eval (p.val α (emb.patch i).n) x) ''
            {p | p ∈ oc.2.2.2.1}) := by
        rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        change g ∈ chartGens q (emb.patch i).n i.val Fs ++ oc.2.2.2.1 at hg
        rw [List.mem_append] at hg
        rcases hg with hg | hp
        · have hker : g.val α (emb.patch i).n ∈ RingHom.ker (emb.patch i).substitution := by
            rw [henc.ker_eq i]
            exact Ideal.subset_span ⟨g, hg, rfl⟩
          change φ_x ((emb.patch i).substitution (g.val α (emb.patch i).n)) ∈ _
          rw [RingHom.mem_ker.mp hker, map_zero]
          exact Ideal.zero_mem _
        · rw [hψ_eval]
          exact Ideal.subset_span ⟨g, hp, rfl⟩
      have hmem := himg (Ideal.mem_map_of_mem ψ_alg hk_rad)
      rwa [map_pow, hψ_eval] at hmem
    have h1_mem : (1 : X.Os x) ∈
        Ideal.span ((fun p : Poly => (emb.patch i).eval (p.val α (emb.patch i).n) x) '' {p | p ∈ oc.2.2.2.1}) :=
      Ideal.eq_top_of_isUnit_mem _ hspan_rad (hqi.pow k_rad) ▸ Submodule.mem_top
    have hex_unit : ∃ p ∈ oc.2.2.2.1, IsUnit ((emb.patch i).eval (p.val α (emb.patch i).n) x) := by
      by_contra! hnu
      have hle : Ideal.span ((fun p : Poly => (emb.patch i).eval (p.val α (emb.patch i).n) x) '' {p | p ∈ oc.2.2.2.1}) ≤
          IsLocalRing.maximalIdeal (X.Os x) := by
        rw [Ideal.span_le]
        rintro _ ⟨p, hp, rfl⟩
        exact (IsLocalRing.mem_maximalIdeal _).mpr (hnu p hp)
      exact (IsLocalRing.maximalIdeal.isMaximal (X.Os x)).ne_top
        (Ideal.eq_top_of_isUnit_mem _ (hle h1_mem) isUnit_one)
    obtain ⟨p, hp_mem, hp_unit⟩ := hex_unit
    obtain ⟨r, hr, hr_eq⟩ := List.getElem_of_mem hp_mem
    have hr_m : r < m := hpsl_len ▸ hr
    refine ⟨⟨r, hr_m⟩, ?_⟩
    rw [Comparison.generates_iff (Comparison.coord e_pos) (s_pos ⟨r, hr_m⟩) x trivial]
    erw [Comparison.raw_coord, hs_pos]
    dsimp only [ps_raw]
    have hgl := gluedRaw_eq hq π hsm emb henc hcert (fun _ oc => oc.2.2.2.1.getD r []) d
      (fun i0 j0 l0 l'0 hl0 hl'0 => hglue_ps r i0 j0 l0 l'0 hl0 hl'0 hr_m) i hx hoc_mem hqi
    rw [hgl]
    simp only [localSecRaw, dite_eq_left hx, dite_eq_left hqi, dite_eq_left htl]
    have hp_get : oc.2.2.2.1.getD r [] = p := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; exact hr_eq
    rw [hp_get]
    have hvol_unit := isUnit_localVolRaw_of_openCert hq π hsm emb henc i oc hopen hx hqi
    have hX_unit : IsUnit (X_coord emb i x) := (isUnit_X_coord_iff emb i x).mpr hx
    exact ((hp_unit.mul (hqi.unit⁻¹.isUnit.pow _)).mul hvol_unit).mul (hX_unit.pow _)
  let G_pos : Generator X :=
    { L := L_pos
      line := (Comparison.represents_sheaf _).line
      n := m
      s := s_pos
      gen := hgen_pos }
  let mons_lists := homogMonomialLists n d
  let mons := homogMonomials n d
  let M_d := mons.length
  let monomListRaw : List ℕ → X.Raw := fun ml x =>
    (ml.map fun k => if hk : k < emb.n then X_coord emb ⟨k, hk⟩ x else 0).prod
  have hmonom_patch : ∀ (ml : List ℕ) (hbd : ∀ k ∈ ml, k < emb.n)
      (i : Fin emb.n) (x : X) (hx : x ∈ (emb.patch i).U),
      monomListRaw ml x =
        (emb.patch i).eval ((polyDehomogenize i.val [(ml, [(1, 1)])]).val α (emb.patch i).n) x *
          (X_coord emb i x) ^ ml.length := by
    intro ml hbd i x hx
    induction ml with
    | nil =>
      simp only [monomListRaw, List.map_nil, List.prod_nil, polyDehomogenize, List.map_cons,
        List.filter_nil, polyVal_cons'', polyVal_nil'', add_zero, Coeff.eval_cons, Coeff.eval_nil,
        mul_zero, mul_one, monVal'', List.length_nil, pow_zero]
      simp [Patch.eval, AChart.eval]
    | cons k ks ih =>
      have hk : k < emb.n := hbd k (List.mem_cons_self)
      have hks := ih (fun a ha => hbd a (List.mem_cons_of_mem k ha))
      simp only [monomListRaw, List.map_cons, List.prod_cons, dite_eq_left hk] at hks ⊢
      rw [hks, List.length_cons, pow_succ]
      by_cases hki : k = i.val
      · have hke : (⟨k, hk⟩ : Fin emb.n) = i := Fin.ext hki
        rw [hke]
        simp only [polyDehomogenize, List.map_cons, List.filter_cons, bne_iff_ne, ne_eq,
          hki, not_true_eq_false, ↓reduceIte]
        ring
      · have hki' : (k != i.val) = true := by simp [hki]
        have hXk := (X_coord_mul_ratio emb i ⟨k, hk⟩ hx).symm
        have hk' : k < (emb.patch i).n := hk
        simp only [polyDehomogenize, List.map_cons, List.map_nil, List.filter_cons, hki', ↓reduceIte,
          polyVal_cons'', polyVal_nil'', add_zero, Coeff.eval_cons, Coeff.eval_nil, mul_zero,
          Int.cast_one, Nat.cast_one, div_one, map_one, one_mul,
          monVal''_cons, hk', ↓reduceDIte]
        rw [map_mul, Pi.mul_apply, hXk]
        change X_coord emb i x * (emb.patch i).eval (MvPolynomial.X (⟨k, hk⟩ : Fin emb.n)) x *
            ((emb.patch i).eval (monVal'' (emb.patch i).n (List.filter (fun x => x != i.val) ks)) x *
              X_coord emb i x ^ ks.length) =
          (emb.patch i).eval (MvPolynomial.X (⟨k, hk⟩ : Fin emb.n)) x *
            (emb.patch i).eval (monVal'' (emb.patch i).n (List.filter (fun x => x != i.val) ks)) x *
            (X_coord emb i x ^ ks.length * X_coord emb i x)
        ring
  have hmon_reg : ∀ r : Fin M_d, (O1_X ^ d).Reg (monomListRaw (mons_lists.getD r.val [])) := by
    intro r x
    obtain ⟨p_cov, hp_cov, hx⟩ := emb.patches_cover x
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp_cov
    have hr_len : r.val < mons_lists.length := by
      simpa [M_d, mons, homogMonomials, mons_lists] using r.isLt
    have hml_mem : mons_lists.getD r.val [] ∈ mons_lists := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_len]
      exact List.getElem_mem hr_len
    obtain ⟨hlen, hbd⟩ := homogMonomialLists_length_and_bound hml_mem
    have hbd' : ∀ k ∈ mons_lists.getD r.val [], k < emb.n := fun k hk => hne ▸ hbd k hk
    have hreg_p : X.RegAt x ((emb.patch i).eval ((polyDehomogenize i.val [(mons_lists.getD r.val [], [(1, 1)])]).val α (emb.patch i).n)) :=
      (emb.patch i).chart.reg_eval _ x hx
    have hreg_X : (O1_X ^ d).RegAt x ((X_coord emb i) ^ d) := ((reg_X_coord emb i) x).pow d
    refine (hreg_X.left_mul' hreg_p).congr ?_
    filter_upwards [(emb.patch i).U.isOpen.mem_nhds hx] with y hy
    simp only [Pi.mul_apply, Pi.pow_apply, hmonom_patch _ hbd' i y hy, hlen, mul_comm]
  have hneg_lift : ∀ r : Fin M_d, ∃ s : Γ(L_neg, ⊤), Comparison.raw e_neg s = monomListRaw (mons_lists.getD r.val []) :=
    fun r => Comparison.lift_global e_neg (hmon_reg r)
  let s_neg : Fin M_d → Γ(L_neg, ⊤) := fun r => Classical.choose (hneg_lift r)
  have hs_neg : ∀ r : Fin M_d, Comparison.raw e_neg (s_neg r) = monomListRaw (mons_lists.getD r.val []) :=
    fun r => Classical.choose_spec (hneg_lift r)
  have hgen_neg : ∀ x : X, ∃ r : Fin M_d, Generates L_neg (s_neg r) x trivial := by
    intro x
    obtain ⟨p_cov, hp_cov, hx⟩ := emb.patches_cover x
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp_cov
    have hrep_mem : List.replicate d i.val ∈ mons_lists :=
      replicate_mem_homogMonomialLists (hne ▸ i.isLt)
    obtain ⟨r, hr, hr_eq⟩ := List.getElem_of_mem hrep_mem
    have hr_Md : r < M_d := by simpa [M_d, mons, homogMonomials, mons_lists] using hr
    refine ⟨⟨r, hr_Md⟩, ?_⟩
    rw [Comparison.generates_iff (Comparison.coord e_neg) (s_neg ⟨r, hr_Md⟩) x trivial]
    erw [Comparison.raw_coord, hs_neg]
    have hget : mons_lists.getD r [] = List.replicate d i.val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; exact hr_eq
    rw [hget]
    have hmon_rep : monomListRaw (List.replicate d i.val) x = (X_coord emb i x) ^ d := by
      clear hr hr_eq hr_Md hget hrep_mem
      induction d with
      | zero => simp [monomListRaw]
      | succ d' ih =>
        simp only [monomListRaw, List.replicate_succ, List.map_cons, List.prod_cons,
          dite_eq_left i.isLt, pow_succ'] at ih ⊢
        rw [ih]
    rw [hmon_rep]
    exact ((isUnit_X_coord_iff emb i x).mpr hx).pow d
  let G_neg : Generator X :=
    { L := L_neg
      line := (Comparison.represents_sheaf _).line
      n := M_d
      s := s_neg
      gen := hgen_neg }
  have hpres : Nonempty (tensor (pb (𝟙 X) (FixedRank.logCanonicalBundle π (emptyDivisor X))) L_neg ≅ L_pos) := by
    have : Smooth π := hsm.smooth
    have h1 : Comparison.Represents L_X (pb (𝟙 X) (FixedRank.logCanonicalBundle π (emptyDivisor X))) := by
      have h0 := (canonical_represents_logCanonical π).pull (𝟙 X)
      simpa using h0
    have h2 : Comparison.Represents (O1_X ^ d) L_neg := Comparison.represents_sheaf _
    have h3 : Comparison.Represents (L_X * O1_X ^ d)
        (tensor (pb (𝟙 X) (FixedRank.logCanonicalBundle π (emptyDivisor X))) L_neg) := h1.mul h2
    obtain ⟨iso⟩ := h3
    exact ⟨iso⟩
  let P_canon : Presentation (pb (𝟙 X) (FixedRank.logCanonicalBundle π (emptyDivisor X))) :=
    { pos := G_pos
      neg := G_neg
      presents := hpres }
  have hq_unit_of_ne : ∀ {F : Type} [Field F] {y : X.pt F} {i : Fin emb.n} {p : Poly}
      (hy_supp : y.support ∈ (emb.patch i).U)
      (hne0 : y.eval ((emb.patch i).eval (p.val α (emb.patch i).n)) ≠ 0),
      IsUnit ((emb.patch i).eval (p.val α (emb.patch i).n) y.support) := by
    intro F _ y i p _ hne0
    exact isUnit_of_map_unit y.evalOs _ (Ne.isUnit hne0)
  refine ⟨P_canon, ?_, ?_⟩
  · -- `P_canon.Realizes (𝟙 X) (emb.patch i) α (certHeightCodeAt n cert i.val)`
    intro i
    have hi_n : i.val < n := hne ▸ i.isLt
    constructor
    · -- `G_pos.Realizes`
      intro F _ _ y hπ hy
      have hy_supp : y.support ∈ (emb.patch i).U := by simpa [Scheme.pt.support_pt] using hy
      have hcov_i := (hcert'.2 i.val hi_n).1.1
      have hex_oc : ∃ oc ∈ (cert.2.1.getD i.val ((0, []), [])).2,
          y.eval ((emb.patch i).eval (oc.1.1.val α (emb.patch i).n)) ≠ 0 := by
        by_contra! hzero
        let φ_y : Γ(X, (emb.patch i).U) →+* F :=
          y.evalOs.comp (X.presheaf.germ (emb.patch i).U y.support hy_supp).hom
        let ψ_y : MvPolynomial (Fin (emb.patch i).n) K →+* F := φ_y.comp (emb.patch i).substitution
        have hgs_y : ∀ g ∈ chartGens q (emb.patch i).n i.val Fs, ψ_y (g.val α (emb.patch i).n) = 0 := by
          intro g hg
          have hker : g.val α (emb.patch i).n ∈ RingHom.ker (emb.patch i).substitution := by
            rw [henc.ker_eq i]; exact Ideal.subset_span ⟨g, hg, rfl⟩
          change φ_y ((emb.patch i).substitution (g.val α (emb.patch i).n)) = 0
          rw [RingHom.mem_ker.mp hker, map_zero]
        have hcov_i' : checkIdealMem q (emb.patch i).n
            (chartGens q (emb.patch i).n i.val Fs ++ (cert.2.1.getD i.val ((0, []), [])).2.map (·.1.1))
            polyOne (cert.2.1.getD i.val ((0, []), [])).1 = true := by
          have hne' : n = (emb.patch i).n := hne.symm
          cases hne'; exact hcov_i
        have hrad := checkIdealMem_sound hq hcov_i'
        obtain ⟨k_rad, hk_rad⟩ := hrad
        have himg : Ideal.map ψ_y (Ideal.span ((fun g : Poly => g.val α (emb.patch i).n) ''
            {g | g ∈ chartGens q (emb.patch i).n i.val Fs ++ (cert.2.1.getD i.val ((0, []), [])).2.map (·.1.1)})) = ⊥ := by
          rw [Ideal.map_span, Ideal.span_eq_bot]
          rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
          change g ∈ chartGens q (emb.patch i).n i.val Fs ++ (cert.2.1.getD i.val ((0, []), [])).2.map (·.1.1) at hg
          rw [List.mem_append] at hg
          rcases hg with hg | hq'
          · exact hgs_y g hg
          · obtain ⟨oc, hoc, rfl⟩ := List.mem_map.mp hq'
            have hcorr : y.eval ((emb.patch i).eval (oc.1.1.val α (emb.patch i).n)) =
                ψ_y (oc.1.1.val α (emb.patch i).n) :=
              congrArg y.evalOs ((emb.patch i).corr_substitution _ y.support hy_supp).symm
            rw [← hcorr]
            exact hzero oc hoc
        have h1_bot := himg ▸ Ideal.mem_map_of_mem ψ_y hk_rad
        rw [polyOne_val, map_pow, map_one, one_pow] at h1_bot
        exact one_ne_zero (Ideal.mem_bot.mp h1_bot)
      obtain ⟨oc, hoc_mem, hq_ne⟩ := hex_oc
      have hopen := (hcert'.2 i.val hi_n).1.2 oc hoc_mem
      have hopen' := hopen
      simp only [checkOpenCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hopen'
      have htl : oc.1.2.1 < (emb.patch i).n := (hne ▸ hopen'.1.1.1.1.1.1.1.1.1 : oc.1.2.1 < emb.n)
      have hpsl_len : oc.2.2.2.1.length = m := hopen'.1.1.1.2
      have hq_unit := hq_unit_of_ne hy_supp hq_ne
      have hvol_unit := isUnit_localVolRaw_of_openCert hq π hsm emb henc i oc hopen hy_supp hq_unit
      have hX_unit : IsUnit (X_coord emb i y.support) := (isUnit_X_coord_iff emb i y.support).mpr hy_supp
      let u_loc : X.Os y.support :=
        (hq_unit.unit.inv ^ oc.1.2.2.2) *
          localVolRaw hsm (emb.patch i) ⟨oc.1.2.1, htl⟩ y.support *
          (X_coord emb i y.support) ^ d
      have hu_loc_unit : IsUnit u_loc := ((hq_unit.unit⁻¹.isUnit.pow _).mul hvol_unit).mul (hX_unit.pow _)
      have hu_F : IsUnit (y.evalOs u_loc) := hu_loc_unit.map y.evalOs
      let zs : List F := oc.2.2.2.1.map (fun p => Poly.eval p (algebraMap K F α) ((emb.patch i).coord y))
      have hzs_clause : zs ∈ Clause.eval (0, [], [oc.1.1], oc.2.2.2.1)
          (algebraMap K F α) ((emb.patch i).coord (Scheme.Hom.pt (𝟙 X) y)) := by
        refine ⟨[], rfl, by simp, ?_, ?_⟩
        · intro p hp
          rw [List.mem_singleton] at hp; subst hp
          rw [List.append_nil, Scheme.pt.pt_id, poly_eval_eq_patch_eval (emb.patch i) α y hπ oc.1.1]
          exact hq_ne
        · simp [zs, Scheme.pt.pt_id]
      have hzs_mem : zs ∈ Recipe.eval (certHeightCodeAt n cert i.val).1 (algebraMap K F α) ((emb.patch i).coord (Scheme.Hom.pt (𝟙 X) y)) :=
        ⟨_, List.mem_map.mpr ⟨oc, hoc_mem, rfl⟩, hzs_clause⟩
      refine ⟨⟨zs, hzs_mem⟩, fun vs hvs => ?_⟩
      obtain ⟨c, hc_mem, hvs_cl⟩ := hvs
      obtain ⟨oc', hoc'_mem, rfl⟩ := List.mem_map.mp hc_mem
      obtain ⟨ys, hys_len, _, hne', rfl⟩ := hvs_cl
      have hys_nil : ys = [] := List.eq_nil_of_length_eq_zero hys_len
      subst hys_nil
      simp only [List.append_nil, Scheme.pt.pt_id] at hne' ⊢
      have hq'_ne : y.eval ((emb.patch i).eval (oc'.1.1.val α (emb.patch i).n)) ≠ 0 := by
        have := hne' oc'.1.1 (List.mem_singleton_self _)
        rwa [poly_eval_eq_patch_eval (emb.patch i) α y hπ oc'.1.1] at this
      have hopen' := (hcert'.2 i.val hi_n).1.2 oc' hoc'_mem
      have hopen'' := hopen'
      simp only [checkOpenCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hopen''
      have htl' : oc'.1.2.1 < (emb.patch i).n := (hne ▸ hopen''.1.1.1.1.1.1.1.1.1 : oc'.1.2.1 < emb.n)
      have hpsl'_len : oc'.2.2.2.1.length = m := hopen''.1.1.1.2
      have hq'_unit := hq_unit_of_ne hy_supp hq'_ne
      have hvol'_unit := isUnit_localVolRaw_of_openCert hq π hsm emb henc i oc' hopen' hy_supp hq'_unit
      let u'_loc : X.Os y.support :=
        (hq'_unit.unit.inv ^ oc'.1.2.2.2) *
          localVolRaw hsm (emb.patch i) ⟨oc'.1.2.1, htl'⟩ y.support *
          (X_coord emb i y.support) ^ d
      have hu'_loc_unit : IsUnit u'_loc := ((hq'_unit.unit⁻¹.isUnit.pow _).mul hvol'_unit).mul (hX_unit.pow _)
      have hu'_F : IsUnit (y.evalOs u'_loc) := hu'_loc_unit.map y.evalOs
      rw [G_pos.valueLists_eq e_pos y]
      refine ⟨hu'_F.unit⁻¹, ?_⟩
      apply List.ext_getElem (by simp [G_pos, hpsl'_len])
      intro r hr1 hr2
      simp only [G_pos, List.getElem_map, List.getElem_ofFn, hs_pos]
      change _ = _ * y.evalOs (ps_raw ⟨r, by simpa [G_pos] using hr2⟩ y.support)
      dsimp only [ps_raw]
      have hgl := gluedRaw_eq hq π hsm emb henc hcert (fun _ oc => oc.2.2.2.1.getD r []) d
        (fun i0 j0 l0 l'0 hl0 hl'0 => hglue_ps r i0 j0 l0 l'0 hl0 hl'0 (by simpa [G_pos] using hr2))
        i hy_supp hoc'_mem hq'_unit
      rw [hgl]
      simp only [localSecRaw, dite_eq_left_of_eq_true (eq_true hy_supp),
        dite_eq_left_of_eq_true (eq_true hq'_unit), dite_eq_left_of_eq_true (eq_true htl')]
      have hp_get : oc'.2.2.2.1[r]'(by simpa [zs] using hr1) = oc'.2.2.2.1.getD r [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
      rw [← hp_get, poly_eval_eq_patch_eval (emb.patch i) α y hπ _]
      have hmul : y.evalOs ((emb.patch i).eval ((oc'.2.2.2.1[r]'(by simpa [zs] using hr1)).val α (emb.patch i).n) y.support *
            hq'_unit.unit.inv ^ oc'.1.2.2.2 *
            localVolRaw hsm (emb.patch i) ⟨oc'.1.2.1, htl'⟩ y.support *
            X_coord emb i y.support ^ d) =
          y.evalOs ((emb.patch i).eval ((oc'.2.2.2.1[r]'(by simpa [zs] using hr1)).val α (emb.patch i).n) y.support) * y.evalOs u'_loc := by
        simp only [u'_loc, map_mul]; ring
      rw [hmul, mul_left_comm, show (↑hu'_F.unit⁻¹ : F) * y.evalOs u'_loc = 1 from hu'_F.unit.inv_val, mul_one]
      rfl
    · -- `G_neg.Realizes`
      intro F _ _ y hπ hy
      have hy_supp : y.support ∈ (emb.patch i).U := by simpa [Scheme.pt.support_pt] using hy
      have hX_unit : IsUnit (X_coord emb i y.support) := (isUnit_X_coord_iff emb i y.support).mpr hy_supp
      have hXd_F : IsUnit (y.evalOs ((X_coord emb i y.support) ^ d)) := (hX_unit.pow d).map y.evalOs
      let mons_i := mons.map (polyDehomogenize i.val)
      let zs : List F := mons_i.map (fun p => Poly.eval p (algebraMap K F α) ((emb.patch i).coord y))
      have hzs_clause : zs ∈ Clause.eval (0, [], [polyOne], mons_i)
          (algebraMap K F α) ((emb.patch i).coord (Scheme.Hom.pt (𝟙 X) y)) := by
        refine ⟨[], rfl, by simp, ?_, ?_⟩
        · intro p hp
          rw [List.mem_singleton] at hp; subst hp
          rw [List.append_nil, Scheme.pt.pt_id, poly_eval_eq_patch_eval (emb.patch i) α y hπ polyOne]
          rw [polyOne_val, map_one, map_one]
          exact one_ne_zero
        · simp [zs, Scheme.pt.pt_id]
      have hzs_mem : zs ∈ Recipe.eval (certHeightCodeAt n cert i.val).2 (algebraMap K F α) ((emb.patch i).coord (Scheme.Hom.pt (𝟙 X) y)) :=
        ⟨_, List.mem_singleton_self _, hzs_clause⟩
      refine ⟨⟨zs, hzs_mem⟩, fun vs hvs => ?_⟩
      obtain ⟨c, hc_mem, hvs_cl⟩ := hvs
      dsimp only [certHeightCodeAt] at hc_mem
      rw [List.mem_singleton] at hc_mem; subst hc_mem
      obtain ⟨ys, hys_len, _, _, rfl⟩ := hvs_cl
      have hys_nil : ys = [] := List.eq_nil_of_length_eq_zero hys_len
      subst hys_nil
      simp only [List.append_nil, Scheme.pt.pt_id]
      rw [G_neg.valueLists_eq e_neg y]
      refine ⟨hXd_F.unit⁻¹, ?_⟩
      apply List.ext_getElem (by simp [G_neg, M_d, mons, d])
      intro r hr1 hr2
      simp only [G_neg, List.getElem_map, List.getElem_ofFn, hs_neg]
      have hr_len : r < mons_lists.length := by simpa [G_neg, M_d, mons, homogMonomials, mons_lists] using hr2
      have hml_mem : mons_lists.getD r [] ∈ mons_lists := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_len]; exact List.getElem_mem hr_len
      obtain ⟨hlen, hbd⟩ := homogMonomialLists_length_and_bound hml_mem
      have hbd' : ∀ k ∈ mons_lists.getD r [], k < emb.n := fun k hk => hne ▸ hbd k hk
      change _ = _ * y.evalOs (monomListRaw (mons_lists.getD r []) y.support)
      rw [hmonom_patch _ hbd' i y.support hy_supp, hlen, map_mul]
      have hget_mon : (homogMonomials n d)[r]'(by simpa [mons, mons_i] using hr1) =
          [(mons_lists.getD r [], [(1, 1)])] := by
        simp [homogMonomials, mons_lists, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_len]
      rw [show (homogMonomials n cert.1.1)[r]'(by simpa [mons, mons_i] using hr1) =
          [(mons_lists.getD r [], [(1, 1)])] from hget_mon,
        poly_eval_eq_patch_eval (emb.patch i) α y hπ _]
      rw [mul_left_comm, show (↑hXd_F.unit⁻¹ : F) * y.evalOs ((X_coord emb i y.support) ^ d) = 1 from
        hXd_F.unit.inv_val, mul_one]
      rfl
  · -- `0 ≤ P_canon.height y` outside `V(s₀)`
    intro F _ _ _ _ y hπ ⟨i, oc, hoc_mem, hy_supp, hq_ne, hs0_ne⟩
    have hi_n : i.val < n := hne ▸ i.isLt
    have hopen := (hcert'.2 i.val hi_n).1.2 oc hoc_mem
    have hopen' := hopen
    simp only [checkOpenCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hopen'
    have htl : oc.1.2.1 < (emb.patch i).n := (hne ▸ hopen'.1.1.1.1.1.1.1.1.1 : oc.1.2.1 < emb.n)
    have hpsl_len : oc.2.2.2.1.length = m := hopen'.1.1.1.2
    have hmons_le : ((homogMonomials n d).map (polyDehomogenize i.val)).length ≤ m := hopen'.1.1.2
    have hpref := hopen'.1.2
    have hq_unit := hq_unit_of_ne hy_supp hq_ne
    have hvol_unit := isUnit_localVolRaw_of_openCert hq π hsm emb henc i oc hopen hy_supp hq_unit
    have hX_unit : IsUnit (X_coord emb i y.support) := (isUnit_X_coord_iff emb i y.support).mpr hy_supp
    let u_pos : X.Os y.support :=
      (hq_unit.unit.inv ^ oc.1.2.2.2) *
        localVolRaw hsm (emb.patch i) ⟨oc.1.2.1, htl⟩ y.support *
        (X_coord emb i y.support) ^ d
    have hu_pos_unit : IsUnit u_pos := ((hq_unit.unit⁻¹.isUnit.pow _).mul hvol_unit).mul (hX_unit.pow _)
    have hs0_F : y.eval ((emb.patch i).eval (oc.2.2.1.1.val α (emb.patch i).n)) ≠ 0 := hs0_ne
    have hu_F_pos : y.evalOs u_pos ≠ 0 := (hu_pos_unit.map y.evalOs).ne_zero
    have hXd_F : y.evalOs ((X_coord emb i y.support) ^ d) ≠ 0 := ((hX_unit.pow d).map y.evalOs).ne_zero
    apply presentation_height_nonneg_of_scaled_subset P_canon y
    intro us hus vs hvs
    rw [G_pos.valueLists_eq e_pos y] at hus
    rw [G_neg.valueLists_eq e_neg y] at hvs
    obtain ⟨up, rfl⟩ := hus
    obtain ⟨un, rfl⟩ := hvs
    refine ⟨up.val * y.evalOs u_pos * y.eval ((emb.patch i).eval (oc.2.2.1.1.val α (emb.patch i).n)) *
        (un.val * y.evalOs ((X_coord emb i y.support) ^ d))⁻¹, ?_, ?_⟩
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero up.ne_zero hu_F_pos) hs0_F)
        (inv_ne_zero (mul_ne_zero un.ne_zero hXd_F))
    · intro a
      have ha_m : a.val < m := lt_of_lt_of_le (by
        have h1 : a.val < (homogMonomials n d).length := a.isLt
        simpa [List.length_map] using h1) hmons_le
      have ha_Md : a.val < M_d := a.isLt
      refine ⟨⟨a.val, ha_m⟩, ?_⟩
      dsimp only [P_canon, G_pos, G_neg, ps_raw]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, ha_Md, ha_m, ↓reduceDIte,
        Option.getD_some, hs_pos, hs_neg]
      rw [← List.getD_eq_getElem?_getD]
      change ↑up * y.evalOs (gluedRaw hq π hsm emb henc hcert (fun _ oc => oc.2.2.2.1.getD a.val []) d y.support) =
        _ * _ * _ * _ * (↑un * y.evalOs (monomListRaw (mons_lists.getD a.val []) y.support))
      have hgl := gluedRaw_eq hq π hsm emb henc hcert (fun _ oc => oc.2.2.2.1.getD a.val []) d
        (fun i0 j0 l0 l'0 hl0 hl'0 => hglue_ps a.val i0 j0 l0 l'0 hl0 hl'0 ha_m) i hy_supp hoc_mem hq_unit
      rw [hgl]
      simp only [localSecRaw, dite_eq_left hy_supp, dite_eq_left hq_unit, dite_eq_left htl]
      have ha_len : a.val < mons_lists.length := by
        simp [P_canon, G_neg, M_d, mons, homogMonomials] at ha_Md; exact ha_Md
      simp only [List.all_eq_true, List.mem_range] at hpref
      have hpeq := hpref a.val (by simpa [homogMonomials, mons_lists] using ha_len)
      have hpeq' : polyEq q (emb.patch i).n (oc.2.2.2.1.getD a.val [])
          (polyMul q (emb.patch i).n oc.2.2.1.1
            ((List.map (polyDehomogenize i.val) (homogMonomials (emb.patch i).n cert.1.1)).getD a.val [])) = true := by
        have hne' : n = (emb.patch i).n := hne.symm
        cases hne'; exact hpeq
      have hpeq_val := (polyEq_iff hq (emb.patch i).n _ _).mp hpeq'
      have heval_eq : (emb.patch i).eval ((oc.2.2.2.1.getD a.val []).val α (emb.patch i).n) y.support =
          (emb.patch i).eval (oc.2.2.1.1.val α (emb.patch i).n) y.support *
            (emb.patch i).eval (((homogMonomials n d).map (polyDehomogenize i.val)).getD a.val [] |>.val α (emb.patch i).n) y.support := by
        rw [hpeq_val, polyMul_val hq, map_mul, Pi.mul_apply]
        have hne' : n = (emb.patch i).n := hne.symm
        cases hne'; rfl
      rw [heval_eq]
      have hml_mem : mons_lists.getD a.val [] ∈ mons_lists := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_len]; exact List.getElem_mem ha_len
      obtain ⟨hlen, hbd⟩ := homogMonomialLists_length_and_bound hml_mem
      have hbd' : ∀ k ∈ mons_lists.getD a.val [], k < emb.n := fun k hk => hne ▸ hbd k hk
      rw [hmonom_patch _ hbd' i y.support hy_supp, hlen]
      have hget_dehom : ((homogMonomials n d).map (polyDehomogenize i.val)).getD a.val [] =
          polyDehomogenize i.val [(mons_lists.getD a.val [], [(1, 1)])] := by
        simp [homogMonomials, mons_lists, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_len]
      rw [hget_dehom, map_mul, map_mul, map_mul]
      dsimp only [Scheme.pt.eval]
      have hnz : un.val * y.evalOs ((X_coord emb i y.support) ^ d) ≠ 0 := mul_ne_zero un.ne_zero hXd_F
      field_simp [hnz]
      simp only [u_pos, map_mul, RingHom.comp_apply, Pi.evalRingHom_apply]
      ring

end JSP1049
