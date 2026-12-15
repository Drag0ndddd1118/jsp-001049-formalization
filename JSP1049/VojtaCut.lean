import JSP1049.CanonicalSearch
import JSP1049.DiscBound
import OAI.NumberTheory.EffectiveVojta.Main
import OAI.NumberTheory.EffectiveVojta.SolverTheorems
import OAI.NumberTheory.EffectiveVojta.ProjectiveSetup
import OAI.NumberTheory.EffectiveVojta.HomogeneousExceptionalEquation

/-!
# Effective Vojta Cut on Curves of Genus ≥ 2

Constructs the `EffectiveVojta.Input` from `CurveInput` and `CanonCert`, invokes
`OAI.NumberTheory.EffectiveVojta.prescribed_correct` with prescribed constant
`prescribedC q_L`, and proves that every `L`-rational point outside the resulting
proper closed exceptional locus `cut.homogeneous` must vanish on `s₀` on every
principal open `D(oc.1.1)` of `cert`.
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

/-! ## 1. Computable Vojta input construction and `Partrec` cut solver -/

/-- Build the `EffectiveVojta.Input` from `(inp, cert)` with `b = max 1 [L:ℚ]` and `ε = 1/2`. -/
def buildVojtaInput (inp : CurveInput) (cert : CanonCert) : OAI.NumberTheory.EffectiveVojta.Input :=
  let q_K := inp.1.1.1
  let q_L := inp.1.2
  let n := inp.2.1
  let Fs := inp.2.2
  let patches := (List.range n).map fun i =>
    (EqProjective.chart (n, Fs) i,
      (certHeightCodeAt n cert i, certHeightCodeAt n cert i, emptyContactCode n))
  let b := max 1 ((coeffTrim q_L).length - 1)
  let ε : Effective.RatCode := (1, 2)
  ((q_K, patches), (b, ε))

section Computability

@[local effect] theorem eff_polyX : Eff Poly.X := by
  eff_intro k; unfold Poly.X; eff

@[local effect] theorem eff_emptyContactCode : Eff emptyContactCode := by
  eff_intro n; unfold emptyContactCode ContactCode.homogeneous idRecipe polyOne; eff

theorem computable_emptyContactCode : Computable emptyContactCode :=
  eff_iff_computable.mp eff_emptyContactCode

@[local effect] theorem eff_certHeightCodeAt : Eff certHeightCodeAt := by
  have h : Eff (fun x : ℕ × CanonCert × ℕ => certHeightCodeAt x.1 x.2.1 x.2.2) :=
    eff_iff_computable.mpr computable_certHeightCodeAt
  eff_intro n cert i
  change Runs _ _ (getE ((fun x : ℕ × CanonCert × ℕ => certHeightCodeAt x.1 x.2.1 x.2.2) (n, cert, i)))
  eff

@[local effect] theorem eff_chart : Eff EqProjective.chart := by
  have h : Eff (Function.uncurry EqProjective.chart) :=
    eff_iff_computable.mpr EqProjective.primrec_chart.to_comp
  eff_intro p i
  change Runs _ _ (getE ((Function.uncurry EqProjective.chart) (p, i)))
  eff

theorem computable_buildVojtaInput : Computable₂ buildVojtaInput := by
  have htrim : Eff coeffTrim := eff_iff_computable.mpr computable_coeffTrim
  refine eff_iff_computable.mp ?_
  eff_intro p
  unfold buildVojtaInput
  eff

end Computability

/-- `Partrec` prescribed-constant Vojta solver from `OAI`. -/
def f_prescribed : OAI.NumberTheory.EffectiveVojta.Input × ℤ →. Cut :=
  Classical.choose OAI.NumberTheory.EffectiveVojta.prescribed_correct

theorem partrec_f_prescribed : Partrec f_prescribed :=
  (Classical.choose_spec OAI.NumberTheory.EffectiveVojta.prescribed_correct).1

/-- `Partrec` Vojta cut finder on `(inp, cert)`. -/
def findVojtaCut : CurveInput × CanonCert →. Cut :=
  fun p => f_prescribed (buildVojtaInput p.1 p.2, prescribedC p.1.1.2)

  theorem partrec_findVojtaCut : Partrec findVojtaCut :=
  partrec_f_prescribed.comp (Computable.pair computable_buildVojtaInput
    (computable_prescribedC.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))))

/-! ## 2. Soundness & Termination of `findVojtaCut` -/

attribute [local instance] FieldOfDefinition.num

/-- Given `inp.Encodes` and a valid `cert` on a smooth proper integral curve of genus ≥ 2,
`findVojtaCut (inp, cert)` terminates and returns a `cut : Cut` whose homogeneous locus `Z`
is proper closed in `X`, and every `L`-rational point outside `Z` vanishes on `oc.2.2.1.1`
on every principal open `D(oc.1.1)` of `cert` containing it. -/
theorem vojtaCut_terminates_and_sound
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp K) [IsProper π] [GeometricallyIntegral π]
    (hsm : SmoothN π 1) (emb : ProjectiveEmbedding π)
    {inp : CurveInput} {α : K} {β : L}
    (henc : inp.Encodes π hsm emb α β)
    (hdim_sec : 2 ≤ OAI.NumberTheory.Vojta.dimensionOfSections π
      (FixedRank.logCanonicalBundle π (emptyDivisor X)))
    (hkrull : topologicalKrullDim X = 1)
    {cert : CanonCert}
    (hcert : checkCanonCert inp.1.1.1 inp.2.1 inp.2.2 cert = true) :
    ∃ cut ∈ findVojtaCut (inp, cert), ∃ Z : Set X,
      emb.Cuts Z [cut.homogeneous.val α emb.n] ∧ IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ (y : X.pt L), π.pt y = Sp.pt (algebraMap K L) → y.support ∉ Z →
        ∀ (i : Fin emb.n) (oc : OpenCert),
          oc ∈ (cert.2.1.getD i.val ((0, []), [])).2 →
          y.support ∈ (emb.patch i).U →
          y.eval ((emb.patch i).eval (oc.1.1.val α (emb.patch i).n)) ≠ 0 →
          y.eval ((emb.patch i).eval (oc.2.2.1.1.val α (emb.patch i).n)) = 0 := by
  have hne : emb.n = inp.2.1 := henc.hchart.n_eq
  obtain ⟨P_canon, hreal, hnonneg⟩ := canonCert_sound henc.hqK π hsm emb henc.hchart cert hcert
  have : Smooth π := hsm.smooth
  have hline_log : IsLine (FixedRank.logCanonicalBundle π (emptyDivisor X)) :=
    (canonical_represents_logCanonical π).line
  have hbig_log : Big π (FixedRank.logCanonicalBundle π (emptyDivisor X)) :=
    big_canonical_of_genus_ge_two π hkrull hdim_sec
  have hnonempty : ∃ p ∈ emb.patches, (p.U : Set X).Nonempty := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    obtain ⟨p, hp, hx⟩ := emb.patches_cover x₀
    exact ⟨p, hp, x₀, hx⟩
  let b_val : ℕ := max 1 ((coeffTrim inp.1.2).length - 1)
  let P : Problem :=
    { K := K
      X := X
      π := π
      proper := inferInstance
      smooth := hsm.smooth
      integral := inferInstance
      D := emptyDivisor X
      nc := emptyDivisor_nc π
      err := FixedRank.logCanonicalBundle π (emptyDivisor X)
      line := hline_log
      big := hbig_log
      Y := X
      f := 𝟙 X
      integralY := inferInstance
      projective := by rw [Category.id_comp]; exact emb.projective
      patches := emb.patches
      iso_over := fun _ _ => inferInstance
      nonempty := hnonempty
      hKD := P_canon
      hA := P_canon
      contact := Contact.homog ((emptyDivisor_support π).symm ▸ emptyHomogContact emb)
      b := b_val
      ε := 1 / 2
      degree_pos := le_max_left _ _
      eps_pos := by norm_num }
  have hP_enc : P.Encoded α (buildVojtaInput inp cert) := by
    refine ⟨henc.hqK, rfl, by norm_num [buildVojtaInput, RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat], ?_⟩
    have hcharts := (henc.hchart.toEqProjective).charts
    rw [List.forall₂_iff_get]
    refine ⟨?_, ?_⟩
    · simp [P, ProjectiveEmbedding.patches, buildVojtaInput, hne]
    · intro k hk1 hk2
      have hk_emb : k < emb.n := by simpa [P, ProjectiveEmbedding.patches] using hk1
      have hk_inp : k < inp.2.1 := hne ▸ hk_emb
      simp only [P, ProjectiveEmbedding.patches, buildVojtaInput, List.get_eq_getElem,
        List.getElem_ofFn, List.getElem_map, List.getElem_range]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hch := (List.forall₂_iff_get.mp hcharts).2 k hk1 (by simpa [EqProjective.charts, hne] using hk_emb)
        simpa [P, ProjectiveEmbedding.patches, EqProjective.charts, hne] using hch
      · simpa [P, hne] using hreal ⟨k, hk_emb⟩
      · simpa [P, hne] using hreal ⟨k, hk_emb⟩
      · convert emptyHomogContact_presented emb α ⟨k, hk_emb⟩ using 1
        · exact emptyDivisor_support π
        · have hheq : ∀ {D₁ D₂ : Set X} (h : D₁ = D₂) (c : HomogContact π D₁),
              Contact.homog (h ▸ c) ≍ Contact.homog c := by
            rintro D _ rfl c; rfl
          exact hheq (emptyDivisor_support π).symm (emptyHomogContact emb)
        · simp [hne]
  have hdim_pos : 0 < topologicalKrullDim P.X := by
    change 0 < topologicalKrullDim X
    rw [hkrull]; exact zero_lt_one
  obtain ⟨cut, hcut_mem, hP_solved⟩ :=
    (Classical.choose_spec OAI.NumberTheory.EffectiveVojta.prescribed_correct).2
      (buildVojtaInput inp cert) P α hP_enc hdim_pos (prescribedC inp.1.2)
  obtain ⟨Z, hZ_cuts, hZ_closed, hZ_ne, hZ_corr⟩ := hP_solved.homogeneous emb rfl
  refine ⟨cut, hcut_mem, Z, hZ_cuts, hZ_closed, hZ_ne, ?_⟩
  intro y hπ_y hy_notZ i oc hoc_mem hy_U hq_ne
  let ι : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let y_alg : X.pt (AlgebraicClosure K) := y.map ι.toRingHom
  have hπ_alg : π.pt y_alg = Sp.pt (algebraMap K (AlgebraicClosure K)) := by
    rw [Scheme.pt.pt_map, hπ_y]
    apply Sp.ptEquiv.injective
    ext c
    change ((Sp.pt (algebraMap K L)).map ι.toRingHom).toRingHom c =
      (Sp.pt (algebraMap K (AlgebraicClosure K))).toRingHom c
    rw [Sp.toRingHom_map, Sp.toRingHom_pt, Sp.toRingHom_pt]
    exact ι.commutes c
  let x : AlgPt π := ⟨y_alg.hom, congrArg Scheme.pt.hom hπ_alg⟩
  have hsupp_eq : supp x.val = y.support := y.support_map ι.toRingHom
  have hx_notZ : supp x.val ∉ Z := hsupp_eq ▸ hy_notZ
  have hx_notD : supp x.val ∉ P.D.support := by
    change supp x.val ∉ ((emptyDivisor X).support : Set X)
    rw [emptyDivisor_support π]
    exact Set.notMem_empty _
  let F : FieldOfDefinition x := OAI.NumberTheory.Vojta.Comparison.field x
  let ι_sub : L →+* ι.fieldRange := RingHom.codRestrict ι.toRingHom ι.fieldRange (fun z => ⟨z, rfl⟩)
  have hF_le : F.F ≤ ι.fieldRange := by
    have hcomp : ι.toRingHom = ι.fieldRange.subtype.comp ι_sub := rfl
    have h_ext : spMap ι.fieldRange.subtype ≫ (y.map ι_sub).hom = x.val := by
      change spMap ι.fieldRange.subtype ≫ spMap ι_sub ≫ y.hom = spMap ι.toRingHom ≫ y.hom
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hcomp]
    have h_over : (y.map ι_sub).hom ≫ π = spMap (algebraMap K ι.fieldRange) := by
      have hpt := Scheme.pt.pt_map π y ι_sub
      rw [hπ_y] at hpt
      have hsp : (Sp.pt (algebraMap K L)).map ι_sub = Sp.pt (algebraMap K ι.fieldRange) := by
        rw [Sp.pt_map]
        congr 1
        ext c
        exact ι.commutes c
      rw [hsp] at hpt
      exact congrArg Scheme.pt.hom hpt
    exact F.minimal ι.fieldRange ⟨(y.map ι_sub).hom, h_over⟩ h_ext
  let e_FL : F.F →+* L :=
    (AlgEquiv.ofInjectiveField ι).symm.toRingEquiv.toRingHom.comp
      (RingHom.codRestrict F.F.subtype ι.range
        (fun z => by
          obtain ⟨w, hw⟩ := hF_le z.2
          exact ⟨w, hw⟩))
  have : Algebra F.F L := e_FL.toAlgebra
  have hdeg_le : Module.finrank P.K F.F ≤ P.b := by
    have h1 : Module.finrank K F.F ≤ Module.finrank ℚ F.F := by
      have : Module.finrank ℚ F.F = Module.finrank ℚ K * Module.finrank K F.F :=
        (Module.finrank_mul_finrank ℚ K F.F).symm
      have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
      nlinarith
    have h2 : Module.finrank ℚ F.F ≤ Module.finrank ℚ L := by
      have : Module.finrank ℚ L = Module.finrank ℚ F.F * Module.finrank F.F L :=
        (Module.finrank_mul_finrank ℚ F.F L).symm
      have hpos : 0 < Module.finrank F.F L := Module.finrank_pos
      nlinarith
    have h3 : Module.finrank ℚ L = (coeffTrim inp.1.2).length - 1 :=
      (coeffTrim_deg_eq_finrank henc.hqL).symm
    change Module.finrank K F.F ≤ max 1 ((coeffTrim inp.1.2).length - 1)
    omega
  have hbound := (hZ_corr x hx_notZ hx_notD F hdeg_le).2 ⟨x.val⟩ (Category.comp_id _)
  have hcount0 : P.contact.count ⟨F.desc.val⟩ = 0 := by
    convert emptyHomogContact_count_zero emb ⟨F.desc.val⟩
    · exact emptyDivisor_support π
    · exact eqRec_heq _ _
  have hneg_ht : P_canon.height y_alg < 0 := by
    have h1 : P_canon.height y_alg ≤
        normalizedLogDiscriminant F.F + (1 / 2 : ℝ) * P_canon.height y_alg + (prescribedC inp.1.2 : ℝ) := by
      simpa [P, hcount0] using hbound
    have h2 : (1 / 2 : ℝ) * P_canon.height y_alg ≤
        normalizedLogDiscriminant F.F + (prescribedC inp.1.2 : ℝ) := by linarith
    have h3 : normalizedLogDiscriminant F.F + (prescribedC inp.1.2 : ℝ) < 0 :=
      normalizedLogDiscriminant_add_prescribedC_neg henc.hqL
    linarith
  by_contra hs0_ne
  have hy_alg_U : y_alg.support ∈ (emb.patch i).U :=
    (y.support_map ι.toRingHom) ▸ hy_U
  have hq_alg_ne : y_alg.eval ((emb.patch i).eval (oc.1.1.val α (emb.patch i).n)) ≠ 0 := by
    rw [y.eval_map]
    exact map_ne_zero_iff _ ι.toRingHom.injective |>.mpr hq_ne
  have hs0_alg_ne : y_alg.eval ((emb.patch i).eval (oc.2.2.1.1.val α (emb.patch i).n)) ≠ 0 := by
    rw [y.eval_map]
    exact map_ne_zero_iff _ ι.toRingHom.injective |>.mpr hs0_ne
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  have hnonneg_y := hnonneg y_alg hπ_alg ⟨i, oc, hoc_mem, hy_alg_U, hq_alg_ne, hs0_alg_ne⟩
  linarith

end JSP1049
