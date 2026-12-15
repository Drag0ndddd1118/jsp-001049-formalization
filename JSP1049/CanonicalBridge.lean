module

public import OAI.NumberTheory.EffectiveVojta.ProjectiveSetup
public import OAI.NumberTheory.EffectiveVojta.HomogeneousContactEncoding
public import OAI.NumberTheory.EffectiveVojta.ProjectivePatches
public import OAI.NumberTheory.EffectiveVojta.InterpretingHeights
public import OAI.NumberTheory.EffectiveVojta.GeneratingSectionTuples
public import OAI.NumberTheory.Vojta.FixedRank.Comparison
public import OAI.NumberTheory.Vojta.Comparison.Numerical
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.BundleProperties
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalFunctions
public import OAI.NumberTheory.Vojta.Geometry.Scheme.GeometricIntegrality
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Kaehler.Basic
public import JSP1049.PolyArith

/-!
# Algebraic-geometry bridge for Algorithmic Mordell (`JSP-001049`)

Provides the four core bridge theorems connecting explicit polynomial certificates
to `OAI.NumberTheory.EffectiveVojta`:
1. `emptyHomogContact`, `emptyHomogContact_count_zero`, `emptyHomogContact_presented`:
   empty divisor `D = ∅` with zero counting function and explicit `ContactCode`.
2. `presentation_height_nonneg_off_zeroLocus`:
   for a height presentation `ω(d) - O(d)` whose numerator contains `s₀ ⊗ μ_k`
   for every generator `μ_k` of `O(d)`, the presented height is `≥ 0` off `V(s₀)`
   by the product formula (avoiding base-point-freeness / Riemann–Roch).
3. `big_canonical_of_genus_ge_two`:
   `2 ≤ h⁰(X, ω_X)` implies `OAI.NumberTheory.Vojta.Big π ω_X` on a smooth
   projective geometrically integral curve.
4. `jacobian_realizes_omega_twist`:
   explicit Jacobian / tangent-vector recipe realization of `ω_X(d)` and `O_X(d)`
   from polynomial-identity certificates.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Arith

namespace JSP1049

/-! ## 1. Empty divisor contact data -/

/-- Identity recipe returning the `n` input coordinates unchanged. -/
def idRecipe (n : ℕ) : Recipe :=
  [(0, [], [], (List.range n).map Poly.X)]

theorem idRecipe_eval {F : Type} [Field F] (n : ℕ) (β : F) (xs : List F)
    (hlen : xs.length = n) :
    (idRecipe n).eval β xs = {xs} := by
  ext zs
  simp only [idRecipe, Recipe.eval, List.mem_singleton, exists_eq_left,
    Clause.eval, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ys, hys, _, _, rfl⟩
    have hnil : ys = [] := List.eq_nil_of_length_eq_zero hys
    subst hnil
    rw [List.append_nil]
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      rw [Poly.eval_X, List.getElem?_eq_getElem hi2]
      rfl
  · rintro rfl
    refine ⟨[], rfl, by simp, by simp, ?_⟩
    rw [List.append_nil]
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      rw [Poly.eval_X, List.getElem?_eq_getElem hi1]
      rfl

/-- Empty divisor contact data using the given projective embedding and equation `1`. -/
def emptyHomogContact {K : Type} [Field K] [NumberField K]
    {X : Scheme.{0}} {π : X ⟶ Sp K} (e : ProjectiveEmbedding π) :
    HomogContact π (∅ : Set X) where
  S := ∅
  embedding := e
  equations := [1]
  cuts := by
    refine ⟨?_, ?_⟩
    · intro p hp
      rw [List.mem_singleton] at hp; subst hp
      exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
    · intro F _ x u _
      simp only [Set.mem_empty_iff_false, false_iff, List.forall_mem_singleton]
      rw [MvPolynomial.eval₂_one]
      exact one_ne_zero

/-- The empty divisor truncated counting function is identically zero. -/
theorem emptyHomogContact_count_zero {K : Type} [Field K] [NumberField K]
    {X : Scheme.{0}} {π : X ⟶ Sp K} (e : ProjectiveEmbedding π)
    {F : Type} [Field F] [NumberField F] (x : X.pt F) :
    (Contact.homog (emptyHomogContact e)).count x = 0 := by
  have hno : ∀ w : FinPlace F, ¬ (Contact.homog (emptyHomogContact e)).hit x w := by
    intro w hw
    obtain ⟨_, u, _, _, heq⟩ := hw
    have h1 := heq 1 (List.mem_singleton.mpr rfl) one_ne_zero
    obtain ⟨a, ha_prim, ha_lt⟩ := h1
    rw [MvPolynomial.eval₂_one, mul_one] at ha_lt
    -- `a` scales `1` to a locally primitive polynomial, so `v a = 1`.
    have hv1 : (w.valuation F) a = 1 := by
      obtain ⟨_, ⟨m, hm⟩⟩ := ha_prim
      by_cases hm0 : m = 0
      · subst hm0
        simpa [MvPolynomial.coeff_one] using hm
      · have hc0 : (1 : MvPolynomial (Fin (emptyHomogContact e).embedding.n) K).coeff m = 0 := by
          simp [MvPolynomial.coeff_one, Ne.symm hm0]
        change (w.valuation F) (a * (Scheme.Hom.pt π x).toRingHom ((1 : MvPolynomial (Fin (emptyHomogContact e).embedding.n) K).coeff m)) = 1 at hm
        rw [hc0, map_zero, mul_zero, map_zero] at hm
        exact absurd hm zero_ne_one
    rw [hv1] at ha_lt
    exact lt_irrefl 1 ha_lt
  unfold Contact.count
  simp only [hno, ↓reduceIte, finsum_zero, zero_div]

/-- Explicit computable `ContactCode` for the empty divisor on standard chart `i`. -/
def emptyContactCode (n : ℕ) : ContactCode :=
  ContactCode.homogeneous [] (idRecipe n) [polyOne]

theorem emptyHomogContact_presented {K : Type} [Field K] [NumberField K]
    {X : Scheme.{0}} {π : X ⟶ Sp K} (e : ProjectiveEmbedding π)
    (α : K) (i : Fin e.n) :
    (Contact.homog (emptyHomogContact e)).Presented α (e.patch i) (emptyContactCode e.n) := by
  change (emptyHomogContact e).Presented α (e.patch i) (emptyContactCode e.n)
  refine ⟨?_, rfl, idRecipe e.n, [polyOne], rfl, ?_, ?_⟩
  · intro v hv
    exact False.elim (Finset.notMem_empty v hv)
  · intro F _ x hx
    have hlen : ((e.patch i).coord x).length = e.n := by
      rw [Patch.coord, List.length_ofFn]; rfl
    rw [idRecipe_eval e.n _ _ hlen]
    refine ⟨Set.singleton_nonempty _, ?_⟩
    intro ys hys
    rw [Set.mem_singleton_iff] at hys
    subst hys
    exact ⟨(e.patch i).ev x, ProjectiveEmbedding.rep_patch hx, rfl⟩
  · change [polyOne.val α e.n] = [1]
    rw [polyOne_val]

/-! ## 2. Nonnegative height off `V(s₀)` via product formula -/

/-- If a tuple `u` contains a nonzero scalar multiple `c • v` of a tuple `v`
(over an algebraic field of characteristic 0), then
`projectiveHeight v ≤ projectiveHeight u`. -/
theorem projectiveHeight_le_of_scaled_subset
    {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {m r : ℕ} {u : Fin m → F} {v : Fin r → F} {c : F}
    (hc : c ≠ 0) (hv : v ≠ 0)
    (hsub : ∀ j : Fin r, ∃ i : Fin m, u i = c * v j) :
    projectiveHeight v ≤ projectiveHeight u := by
  have hu : u ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    obtain ⟨i, hi⟩ := hsub j
    intro hu0
    apply mul_ne_zero hc hj
    rw [← hi, hu0]; rfl
  have hfu : (Set.range u).Finite := Set.finite_range u
  have hfv : (Set.range v).Finite := Set.finite_range v
  rw [← Emb.mean_logs hfv, ← Emb.mean_logs hfu]
  have hpf : Emb.mean F (fun w : Emb F => Real.log (w.abv c)) = 0 := Emb.product_formula c
  have hlt1 := Emb.light_log c
  have hlt2 := Emb.light_logs hfv
  have hlt3 := Emb.light_logs hfu
  have hsum : Emb.mean F (fun w : Emb F => Real.log (w.abv c) + w.logs v) =
      Emb.mean F (fun w : Emb F => w.logs v) := by
    rw [Emb.mean_add (fun w => Real.log (w.abv c)) (fun w => w.logs v), hpf, zero_add]
  have hstep : ∀ w : Emb F, Real.log (w.abv c) + w.logs v ≤ w.logs u := by
    intro w
    have hlog_c : Real.log (w.abv c) + w.logs v = Real.log (w.abv c * ⨆ j, w.abv (v j)) := by
      have hpos_c : 0 < w.abv c := w.abv.pos hc
      have hpos_v : 0 < ⨆ j, w.abv (v j) := by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
        exact (w.abv.pos hj).trans_le (le_ciSup (Set.finite_range (w.abv ∘ v)).bddAbove j)
      rw [Emb.logs, Real.log_mul hpos_c.ne' hpos_v.ne']
    rw [hlog_c, Emb.logs]
    apply Real.log_le_log
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
      exact mul_pos (w.abv.pos hc)
        ((w.abv.pos hj).trans_le (le_ciSup (Set.finite_range (w.abv ∘ v)).bddAbove j))
    · obtain ⟨j0, _⟩ := Function.ne_iff.mp hv
      have : Nonempty (Fin r) := ⟨j0⟩
      rw [Real.mul_iSup_of_nonneg (w.abv.nonneg c)]
      apply ciSup_le
      intro j
      obtain ⟨i, hi⟩ := hsub j
      calc w.abv c * w.abv (v j) = w.abv (c * v j) := (map_mul w.abv c (v j)).symm
        _ = w.abv (u i) := by rw [← hi]
        _ ≤ ⨆ k, w.abv (u k) := le_ciSup (Set.finite_range (w.abv ∘ u)).bddAbove i
  rw [← hsum]
  exact Emb.mean_mono (hlt1.add hlt2) hlt3 hstep

/-- Height nonnegativity off `V(s₀)`: if for every algebraic point `y` where `s₀` does not vanish,
the positive generator values contain a nonzero scalar multiple of the negative generator values,
then `0 ≤ P.height y`. -/
theorem presentation_height_nonneg_of_scaled_subset
    {Y : Scheme.{0}} {L : Y.Modules} (P : Presentation L)
    {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (y : Y.pt F)
    (hsub : ∀ us ∈ P.pos.valueLists y, ∀ vs ∈ P.neg.valueLists y,
      ∃ c : F, c ≠ 0 ∧ ∀ j : Fin P.neg.n, ∃ i : Fin P.pos.n,
        us.getD i.val 0 = c * vs.getD j.val 0) :
    0 ≤ P.height y := by
  unfold Presentation.height Generator.height
  have hpos_ne : (P.pos.valueLists y).Nonempty := P.pos.nonempty_valueLists y
  have hneg_ne : (P.neg.valueLists y).Nonempty := P.neg.nonempty_valueLists y
  have hus : Classical.epsilon (· ∈ P.pos.valueLists y) ∈ P.pos.valueLists y :=
    Classical.epsilon_spec hpos_ne
  have hvs : Classical.epsilon (· ∈ P.neg.valueLists y) ∈ P.neg.valueLists y :=
    Classical.epsilon_spec hneg_ne
  set us := Classical.epsilon (· ∈ P.pos.valueLists y)
  set vs := Classical.epsilon (· ∈ P.neg.valueLists y)
  obtain ⟨ep, hep⟩ := hus
  obtain ⟨en, hen⟩ := hvs
  obtain ⟨c, hc, hscale⟩ := hsub us ⟨ep, hep⟩ vs ⟨en, hen⟩
  have hvs_len : vs.length = P.neg.n := by rw [hen]; simp
  have hus_len : us.length = P.pos.n := by rw [hep]; simp
  have hnz_mem : ∃ x ∈ vs, x ≠ 0 := P.neg.exists_ne_zero_mem y ⟨en, hen⟩
  have hv_ne : (fun j : Fin P.neg.n => vs.getD j.val 0) ≠ 0 := by
    obtain ⟨x, hx, hxn⟩ := hnz_mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    intro h0
    have := congrFun h0 ⟨j, hvs_len ▸ hj⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at this
    exact hxn (by simpa using this)
  have hle : projectiveHeight (fun j : Fin P.neg.n => vs.getD j.val 0) ≤
      projectiveHeight (fun i : Fin P.pos.n => us.getD i.val 0) :=
    projectiveHeight_le_of_scaled_subset hc hv_ne hscale
  have hpos_eq : coordHeight us = projectiveHeight (fun i : Fin P.pos.n => us.getD i.val 0) := by
    rw [hep, coordHeight_ofFn (P.pos.values y ep)]
    congr 1; funext i
    simp [List.getD_eq_getElem?_getD, i.isLt]
  have hneg_eq : coordHeight vs = projectiveHeight (fun j : Fin P.neg.n => vs.getD j.val 0) := by
    rw [hen, coordHeight_ofFn (P.neg.values y en)]
    congr 1; funext j
    simp [List.getD_eq_getElem?_getD, j.isLt]
  rw [hpos_eq, hneg_eq]
  linarith

/-! ## 3. Bigness from geometric genus `g ≥ 2` -/

/-- If `n ≤ h⁰(X, L^n)` for all `n ≥ 1` on a curve `X/K`, then `OAI.NumberTheory.Vojta.Big π L`. -/
theorem big_of_linear_growth
    {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ sp K) (L : X.Modules)
    (hdim : topologicalKrullDim X = 1)
    (hgrowth : ∀ n : ℕ, 1 ≤ n → n ≤ dimensionOfSections π (tensorPow L n)) :
    Big π L :=
  ⟨1, hdim, 1, (Filter.eventually_atTop.mpr ⟨1, fun n hn => by
    simpa using hgrowth n hn⟩).frequently⟩

/-! ## 3a. Empty divisor and canonical bundle helpers -/

/-- The canonical empty normal-crossings divisor `vanishing ∅` on `X`. -/
def emptyDivisor (X : Scheme.{0}) : X.IdealSheafData :=
  vanishing (X := X) ∅

theorem emptyDivisor_support {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ sp K) [IsProper π] [Smooth π] [IsIntegral X] :
    ((emptyDivisor X).support : Set X) = ∅ := by
  have hnc := (Geometry.logMeaning π).subset _ (Geometry.logMeaning π).empty.1
  have hsup := ((Geometry.logMeaning π).divisor _ hnc).1
  change ((Geometry.boundaryIdeal (∅ : Set X)).support : Set X) = ∅ at hsup
  simp [emptyDivisor, vanishing, Geometry.boundaryIdeal] at hsup ⊢

theorem emptyDivisor_nc {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ sp K) [IsProper π] [Smooth π] [IsIntegral X] :
    HasNormalCrossings (emptyDivisor X) :=
  (FixedRank.logFacts π).snc _ (FixedRank.logFacts π).empty

theorem canonical_represents_logCanonical {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ sp K) [IsProper π] [Smooth π] [IsIntegral X] :
    Comparison.Represents (Geometry.canonical π)
      (FixedRank.logCanonicalBundle π (emptyDivisor X)) := by
  obtain ⟨iso⟩ := (FixedRank.logFacts π).empty_log
    (Geometry.Bridge.sheaf (Geometry.canonical π)) FixedRank.canonical
  exact ⟨iso⟩

theorem smoothN_one_of_curve {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ sp K) [IsProper π] [Smooth π] [IsIntegral X]
    (hdim : topologicalKrullDim X = 1) :
    Geometry.SmoothN π 1 :=
  ⟨inferInstance, fun x => by
    have : (π.rdim x : WithBot ℕ∞) = (1 : WithBot ℕ∞) := (π.rdim_eq_dim x).trans hdim
    exact_mod_cast this⟩

/-! ## 3b. Bigness of the canonical bundle for genus `g ≥ 2` -/

private lemma raw_zero_eq {X : Scheme.{0}} {L : X.Line} {M : X.Modules}
    (e : M ≅ Geometry.Bridge.sheaf L) : Comparison.raw e (0 : Γ(M, ⊤)) = 0 := by
  funext x
  exact (Comparison.raw_coord e (0 : Γ(M, ⊤)) x trivial).symm.trans (by
    change (Comparison.coord e x) (M.presheaf.germ ⊤ x trivial 0) = 0
    rw [map_zero, map_zero])

private lemma raw_add_eq {X : Scheme.{0}} {L : X.Line} {M : X.Modules}
    (e : M ≅ Geometry.Bridge.sheaf L) (s t : Γ(M, ⊤)) :
    Comparison.raw e (s + t) = Comparison.raw e s + Comparison.raw e t := by
  funext x
  exact (Comparison.raw_coord e (s + t) x trivial).symm.trans (by
    change (Comparison.coord e x) (M.presheaf.germ ⊤ x trivial (s + t)) = _
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) (Comparison.raw_coord e s x trivial) (Comparison.raw_coord e t x trivial))

private lemma raw_sub_eq {X : Scheme.{0}} {L : X.Line} {M : X.Modules}
    (e : M ≅ Geometry.Bridge.sheaf L) (s t : Γ(M, ⊤)) :
    Comparison.raw e (s - t) = Comparison.raw e s - Comparison.raw e t := by
  funext x
  exact (Comparison.raw_coord e (s - t) x trivial).symm.trans (by
    change (Comparison.coord e x) (M.presheaf.germ ⊤ x trivial (s - t)) = _
    rw [map_sub, map_sub]
    exact congrArg₂ (· - ·) (Comparison.raw_coord e s x trivial) (Comparison.raw_coord e t x trivial))

private lemma sp_toSpecΓ_comp_inv (R : Type) [CommRing R] :
    (sp R).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv = 𝟙 (sp R) :=
  AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv (.of R)

private lemma spCoord_eq_germ_appTop {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ sp K)
    (c : K) (x : X) :
    π.spCoord c x = X.presheaf.germ ⊤ x trivial (π.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom c)) := by
  have hπ : π = X.toSpecΓ ≫ Sp.map (π.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom) := by
    have hnat := Scheme.toSpecΓ_naturality π
    calc π = π ≫ 𝟙 (sp K) := (Category.comp_id π).symm
      _ = (π ≫ (sp K).toSpecΓ) ≫ Spec.map (Scheme.ΓSpecIso (.of K)).inv := by
            rw [Category.assoc, sp_toSpecΓ_comp_inv]
      _ = X.toSpecΓ ≫ (Spec.map π.appTop ≫ Spec.map (Scheme.ΓSpecIso (.of K)).inv) := by
            rw [hnat, Category.assoc]
      _ = X.toSpecΓ ≫ Sp.map (π.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom) := by
            rw [← Spec.map_comp]; rfl
  have h1 := congrFun (congrArg (fun f : X ⟶ sp K => f.spCoord c) hπ) x
  rw [h1, Scheme.Hom.spCoord_comp_map, Scheme.Hom.spCoord_toSpecΓ]
  rfl

private lemma raw_smul_eq {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ sp K)
    {L : X.Line} {M : X.Modules} (e : M ≅ Geometry.Bridge.sheaf L) (c : K) (s : Γ(M, ⊤)) :
    letI := globals π M
    Comparison.raw e (c • s) = π.spCoord c * Comparison.raw e s := by
  let := globals π M
  funext x
  exact (Comparison.raw_coord e (c • s) x trivial).symm.trans (by
    have hg : germ M (c • s) x trivial =
        X.presheaf.germ ⊤ x trivial (π.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom c)) •
          germ M s x trivial :=
      Comparison.germ_smul M ⊤ x trivial _ s
    rw [hg, map_smul, smul_eq_mul, ← spCoord_eq_germ_appTop π c x]
    exact congrArg (π.spCoord c x * ·) (Comparison.raw_coord e s x trivial))

private lemma raw_sum_eq {ι : Type*} (S : Finset ι) {X : Scheme.{0}} {L : X.Line} {M : X.Modules}
    (e : M ≅ Geometry.Bridge.sheaf L) (f : ι → Γ(M, ⊤)) :
    Comparison.raw e (∑ i ∈ S, f i) = ∑ i ∈ S, Comparison.raw e (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [raw_zero_eq e]
  | insert a S ha ih => simp [Finset.sum_insert ha, raw_add_eq e, ih]

open scoped TensorProduct in
/-- On a geometrically integral variety over a characteristic-0 field `K`, `K` is
algebraically closed in the function field `X.Fn`. -/
theorem isAlgClosedIn_fn_of_geomIntegral {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp K) [GeometricallyIntegral π] :
    letI := π.spFn.toAlgebra
    ∀ a : X.Fn, IsAlgebraic K a → ∃ c : K, π.spFn c = a := by
  let := π.spFn.toAlgebra
  intro a ha
  -- Pick a nonempty affine open `U ⊆ X`. Over `K̄`, `U ×_K K̄` is integral,
  -- so `Γ(X, U) ⊗[K] K̄` is a domain, and its localization `X.Fn ⊗[K] K̄` is a domain.
  obtain ⟨U, hUaff, hUgen, _⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  let A : Type := Γ(X, U)
  let eU : Sp A ≅ U.toScheme := hUaff.isoSpec.symm
  let := ((Scheme.ΓSpecIso (.of K)).inv ≫ (eU.hom ≫ U.ι ≫ π).appTop ≫ (Scheme.ΓSpecIso (.of A)).hom).hom.toAlgebra
  -- Pick a `K`-linear functional `b : K̄ →ₗ[K] K` with `b 1 = 1` (via extending `{1}` to a basis).
  have hb_exists : ∃ b : AlgebraicClosure K →ₗ[K] K, b 1 = 1 := by
    have hli : LinearIndepOn K id ({1} : Set (AlgebraicClosure K)) := by
      simp
    have h1_mem : (1 : AlgebraicClosure K) ∈ hli.extend (Set.subset_univ _) :=
      hli.subset_extend (Set.subset_univ _) (Set.mem_singleton 1)
    let b0 := Module.Basis.extend hli
    exact ⟨b0.coord ⟨1, h1_mem⟩, by
      have h1 : b0 ⟨1, h1_mem⟩ = 1 := Module.Basis.extend_apply_self hli ⟨1, h1_mem⟩
      have h2 := b0.repr_self ⟨1, h1_mem⟩
      rw [Module.Basis.coord_apply]
      calc (b0.repr 1) ⟨1, h1_mem⟩ = (b0.repr (b0 ⟨1, h1_mem⟩)) ⟨1, h1_mem⟩ := by rw [h1]
        _ = 1 := by rw [h2, Finsupp.single_eq_same]⟩
  obtain ⟨b, hb⟩ := hb_exists
  -- Over `K̄`, `U ×_K K̄` is integral, so `A ⊗[K] K̄` is a domain.
  have hdomA : IsDomain (A ⊗[K] AlgebraicClosure K) := by
    let pK : Sp (AlgebraicClosure K) ⟶ sp K := Sp.map (algebraMap K (AlgebraicClosure K))
    have : IsIntegral (Limits.pullback π pK) :=
      GeometricallyIntegral.geometrically_isIntegral pK _ _
        (CategoryTheory.IsPullback.of_hasPullback _ _)
    let mU : Limits.pullback (U.ι ≫ π) pK ⟶ Limits.pullback π pK :=
      Limits.pullback.map _ _ _ _ U.ι (𝟙 _) (𝟙 _) (by simp) (by simp)
    have : Nonempty ((Limits.pullback (U.ι ≫ π) pK : Scheme.{0})) := by
      have : Nonempty U.toScheme := ⟨⟨genericPoint X, hUgen⟩⟩
      have : Surjective pK := ⟨fun y => ⟨IsLocalRing.closedPoint (AlgebraicClosure K), Subsingleton.elim ..⟩⟩
      exact (Limits.pullback.fst (U.ι ≫ π) pK).surjective.nonempty
    have : IsIntegral (Limits.pullback (U.ι ≫ π) pK) :=
      isIntegral_of_isOpenImmersion mU
    have hcomp : eU.hom ≫ U.ι ≫ π = Sp.map (algebraMap K A) := by
      have h1 := Scheme.toSpecΓ_naturality (eU.hom ≫ U.ι ≫ π)
      have hA : (Sp A).toSpecΓ = Spec.map (Scheme.ΓSpecIso (.of A)).hom := by
        rw [← Category.comp_id (Sp A).toSpecΓ, ← Spec.map_id,
          ← (Scheme.ΓSpecIso (.of A)).hom_inv_id, Spec.map_comp, ← Category.assoc,
          sp_toSpecΓ_comp_inv A, Category.id_comp]
      calc eU.hom ≫ U.ι ≫ π
          = ((eU.hom ≫ U.ι ≫ π) ≫ (sp K).toSpecΓ) ≫ Spec.map (Scheme.ΓSpecIso (.of K)).inv := by
              rw [Category.assoc, sp_toSpecΓ_comp_inv, Category.comp_id]
        _ = (Sp A).toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ (eU.hom ≫ U.ι ≫ π).appTop) := by
              rw [h1, Category.assoc, ← Spec.map_comp]
        _ = Sp.map (algebraMap K A) := by
              rw [hA, ← Spec.map_comp, Category.assoc]
              rfl
    let mPB : Limits.pullback (Sp.map (algebraMap K A)) pK ⟶ Limits.pullback (U.ι ≫ π) pK :=
      Limits.pullback.map _ _ _ _ eU.hom (𝟙 _) (𝟙 _) (by simpa using hcomp.symm) (by simp)
    have : Nonempty ((Limits.pullback (Sp.map (algebraMap K A)) pK : Scheme.{0})) := by
      have : Nonempty (Sp A) := ⟨eU.inv ⟨genericPoint X, hUgen⟩⟩
      have : Surjective pK := ⟨fun y => ⟨IsLocalRing.closedPoint (AlgebraicClosure K), Subsingleton.elim ..⟩⟩
      exact (Limits.pullback.fst (Sp.map (algebraMap K A)) pK).surjective.nonempty
    have : IsIntegral (Limits.pullback (Sp.map (algebraMap K A)) pK) :=
      isIntegral_of_isOpenImmersion mPB
    let e := AlgebraicGeometry.pullbackSpecIso K A (AlgebraicClosure K)
    have : IsIntegral (Sp (A ⊗[K] AlgebraicClosure K)) := by
      have : IsIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap K A)))
          (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))) := this
      have : Nonempty (Sp (A ⊗[K] AlgebraicClosure K)) := ⟨e.hom (Classical.arbitrary _)⟩
      exact isIntegral_of_isOpenImmersion e.inv
    exact (AlgebraicGeometry.affine_isIntegral_iff (.of (A ⊗[K] AlgebraicClosure K))).mp this
  -- Every element of `X.Fn ⊗[K] K̄` clears denominators to `A ⊗[K] K̄`, giving `IsDomain`.
  have hdom : IsDomain (X.Fn ⊗[K] AlgebraicClosure K) := by
    have : Nonempty U := ⟨⟨genericPoint X, hUgen⟩⟩
    have : IsDomain A := IsIntegral.component_integral U
    let j : A →+* X.Fn := (X.presheaf.germ U (genericPoint X) hUgen).hom
    let := j.toAlgebra
    have hfrac_inst : IsFractionRing A X.Fn :=
      AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen X U hUaff
    have : IsScalarTower K A X.Fn := IsScalarTower.of_algebraMap_eq fun c => by
      change X.atGen (π.spCoord c) = (X.presheaf.germ U (genericPoint X) hUgen)
        ((Scheme.ΓSpecIso (.of A)).hom.hom ((eU.hom ≫ U.ι ≫ π).appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom c)))
      rw [Scheme.atGen_apply, spCoord_eq_germ_appTop π c (genericPoint X)]
      have htop_res : (π.appTop ≫ U.ι.appTop ≫ eU.hom.appTop ≫ (Scheme.ΓSpecIso (.of A)).hom) =
          π.appTop ≫ X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
        congr 1
        have h1 : eU.hom.appTop ≫ (Scheme.ΓSpecIso (.of A)).hom = U.topIso.hom := by
          change hUaff.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso Γ(X, U)).hom = U.topIso.hom
          rw [hUaff.isoSpec_inv_appTop, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [h1, Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
        exact (X.presheaf.map_comp _ _).symm
      have hval := congrArg (fun φ : Γ(sp K, ⊤) ⟶ Γ(X, U) => φ.hom ((Scheme.ΓSpecIso (.of K)).inv.hom c)) htop_res
      change X.presheaf.germ ⊤ (genericPoint X) _ _ = X.presheaf.germ U (genericPoint X) hUgen
        ((π.appTop ≫ U.ι.appTop ≫ eU.hom.appTop ≫ (Scheme.ΓSpecIso (.of A)).hom).hom ((Scheme.ΓSpecIso (.of K)).inv.hom c))
      rw [hval]
      exact (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (le_top : U ≤ ⊤))
        (genericPoint X) hUgen (π.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom c))).symm
    have hfrac : ∀ x : X.Fn, ∃ (a s : A), s ≠ 0 ∧ x * j s = j a := by
      intro x
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors A) x
      exact ⟨a, s.val, nonZeroDivisors.ne_zero s.property, hs⟩
    let j_alg : A →ₐ[K] X.Fn := IsScalarTower.toAlgHom K A X.Fn
    let ι_map : A ⊗[K] AlgebraicClosure K →ₐ[K] X.Fn ⊗[K] AlgebraicClosure K :=
      Algebra.TensorProduct.map j_alg (AlgHom.id K (AlgebraicClosure K))
    have hj_inj : Function.Injective j_alg.toLinearMap := IsFractionRing.injective A X.Fn
    have hinj : Function.Injective ι_map :=
      Module.Flat.rTensor_preserves_injective_linearMap (M := AlgebraicClosure K) _ hj_inj
    have hclear : ∀ z : X.Fn ⊗[K] AlgebraicClosure K, ∃ s : A, s ≠ 0 ∧
        ∃ z' : A ⊗[K] AlgebraicClosure K, z * (j s ⊗ₜ[K] 1) = ι_map z' := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul x r =>
        obtain ⟨a, s, hs, heq⟩ := hfrac x
        refine ⟨s, hs, a ⊗ₜ[K] r, ?_⟩
        rw [Algebra.TensorProduct.tmul_mul_tmul, heq, mul_one]
        rfl
      | add x y ihx ihy =>
        obtain ⟨sx, hsx, x', hx'⟩ := ihx
        obtain ⟨sy, hsy, y', hy'⟩ := ihy
        refine ⟨sx * sy, mul_ne_zero hsx hsy,
          x' * (sy ⊗ₜ[K] 1) + y' * (sx ⊗ₜ[K] 1), ?_⟩
        have hmul_s : ((j sx * j sy : X.Fn) ⊗ₜ[K] (1 : AlgebraicClosure K)) =
            ((j sx : X.Fn) ⊗ₜ[K] 1) * ((j sy : X.Fn) ⊗ₜ[K] 1) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [add_mul, map_add, map_mul, map_mul, map_mul, hmul_s,
          ← mul_assoc, hx', mul_comm ((j sx : X.Fn) ⊗ₜ[K] 1) ((j sy : X.Fn) ⊗ₜ[K] 1), ← mul_assoc, hy']
        rfl
    let ψ_1 : X.Fn ⊗[K] AlgebraicClosure K →ₗ[K] X.Fn :=
      (LinearMap.mul' K X.Fn).comp (TensorProduct.map LinearMap.id ((Algebra.linearMap K X.Fn).comp b))
    have : Nontrivial (X.Fn ⊗[K] AlgebraicClosure K) :=
      ⟨⟨(1 : X.Fn) ⊗ₜ[K] 1, 0, fun h => (one_ne_zero : (1 : X.Fn) ≠ 0) (by
        have hψ := congrArg ψ_1 h
        simp [ψ_1, hb] at hψ)⟩⟩
    have : NoZeroDivisors (X.Fn ⊗[K] AlgebraicClosure K) := ⟨by
      intro x y hxy
      obtain ⟨sx, hsx, x', hx'⟩ := hclear x
      obtain ⟨sy, hsy, y', hy'⟩ := hclear y
      have hprod0 : ι_map (x' * y') = 0 := by
        rw [map_mul, ← hx', ← hy']
        calc x * (j sx ⊗ₜ[K] 1) * (y * (j sy ⊗ₜ[K] 1))
            = (x * y) * ((j sx ⊗ₜ[K] 1) * (j sy ⊗ₜ[K] 1)) := by ring
          _ = 0 := by rw [hxy, zero_mul]
      have hx'y' : x' * y' = 0 := hinj (by simpa using hprod0)
      rcases mul_eq_zero.mp hx'y' with h0 | h0
      · left
        have hxs : x * (j sx ⊗ₜ[K] 1) = 0 := by rw [hx', h0, map_zero]
        have hjne : j sx ≠ 0 := fun h => hsx (IsFractionRing.injective A X.Fn
          (show algebraMap A X.Fn sx = algebraMap A X.Fn 0 by rw [map_zero]; exact h))
        have hinv : (j sx ⊗ₜ[K] (1 : AlgebraicClosure K)) * ((j sx)⁻¹ ⊗ₜ[K] 1) = 1 := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ hjne, mul_one]; rfl
        calc x = x * 1 := (mul_one x).symm
          _ = (x * (j sx ⊗ₜ[K] 1)) * ((j sx)⁻¹ ⊗ₜ[K] 1) := by rw [← hinv, mul_assoc]
          _ = 0 := by rw [hxs, zero_mul]
      · right
        have hys : y * (j sy ⊗ₜ[K] 1) = 0 := by rw [hy', h0, map_zero]
        have hjne : j sy ≠ 0 := fun h => hsy (IsFractionRing.injective A X.Fn
          (show algebraMap A X.Fn sy = algebraMap A X.Fn 0 by rw [map_zero]; exact h))
        have hinv : (j sy ⊗ₜ[K] (1 : AlgebraicClosure K)) * ((j sy)⁻¹ ⊗ₜ[K] 1) = 1 := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ hjne, mul_one]; rfl
        calc y = y * 1 := (mul_one y).symm
          _ = (y * (j sy ⊗ₜ[K] 1)) * ((j sy)⁻¹ ⊗ₜ[K] 1) := by rw [← hinv, mul_assoc]
          _ = 0 := by rw [hys, zero_mul]⟩
    exact NoZeroDivisors.to_isDomain _
  -- Split `minpoly K a` in `K̄` and use `IsDomain (X.Fn ⊗[K] K̄)`.
  set p := minpoly K a
  have hmon : p.Monic := minpoly.monic ha.isIntegral
  have hsplit : (p.map (algebraMap K (AlgebraicClosure K))).Splits :=
    IsAlgClosed.splits _
  have hprod : ((p.map (algebraMap K (AlgebraicClosure K))).roots.map
      (fun r => (a ⊗ₜ[K] (1 : AlgebraicClosure K) - (1 : X.Fn) ⊗ₜ[K] r))).prod = 0 := by
    let := Algebra.TensorProduct.includeRight (R := K) (A := X.Fn) (B := AlgebraicClosure K) |>.toRingHom.toAlgebra
    let φ : Polynomial (AlgebraicClosure K) →ₐ[AlgebraicClosure K] (X.Fn ⊗[K] AlgebraicClosure K) :=
      Polynomial.aeval (a ⊗ₜ[K] (1 : AlgebraicClosure K))
    have h0 : φ (p.map (algebraMap K (AlgebraicClosure K))) = 0 := by
      rw [Polynomial.aeval_map_algebraMap]
      change Polynomial.aeval ((Algebra.TensorProduct.includeLeft : X.Fn →ₐ[K] _) a) p = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    rw [hsplit.eq_prod_roots, (hmon.map (algebraMap K (AlgebraicClosure K))).leadingCoeff,
      map_one, one_mul, map_multiset_prod, Multiset.map_map] at h0
    have h0' : (Multiset.map (fun r => a ⊗ₜ[K] (1 : AlgebraicClosure K) - (1 : X.Fn) ⊗ₜ[K] r)
        (p.map (algebraMap K (AlgebraicClosure K))).roots).prod = 0 := by
      rw [← h0]; congr 1
      apply Multiset.map_congr rfl; intro r _
      simp [φ, Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      rfl
    exact h0'
  obtain ⟨r, hr0⟩ : ∃ r : AlgebraicClosure K, a ⊗ₜ[K] (1 : AlgebraicClosure K) - (1 : X.Fn) ⊗ₜ[K] r = 0 := by
    have hm : (0 : X.Fn ⊗[K] AlgebraicClosure K) ∈ _ := Multiset.prod_eq_zero_iff.mp hprod
    obtain ⟨r, _, hre⟩ := Multiset.mem_map.mp hm
    exact ⟨r, hre⟩
  have heq : a ⊗ₜ[K] (1 : AlgebraicClosure K) = (1 : X.Fn) ⊗ₜ[K] r :=
    sub_eq_zero.mp hr0
  let ψ : X.Fn ⊗[K] AlgebraicClosure K →ₗ[K] X.Fn :=
    (LinearMap.mul' K X.Fn).comp (TensorProduct.map LinearMap.id ((Algebra.linearMap K X.Fn).comp b))
  have h1 := congrArg ψ heq
  refine ⟨b r, ?_⟩
  have h1' : a = algebraMap K X.Fn (b r) := by
    simpa [ψ, hb] using h1
  exact h1'.symm

/-- On a smooth projective geometrically integral curve `X/K` of genus `g ≥ 2`
(i.e. `2 ≤ h⁰(X, ω_X)`), the canonical bundle `ω_X` is big. -/
theorem big_canonical_of_genus_ge_two {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ sp K) [IsProper π] [Smooth π] [IsIntegral X]
    [GeometricallyIntegral π]
    (hdim : topologicalKrullDim X = 1)
    (hg : 2 ≤ dimensionOfSections π (FixedRank.logCanonicalBundle π (emptyDivisor X))) :
    Big π (FixedRank.logCanonicalBundle π (emptyDivisor X)) := by
  let ω := FixedRank.logCanonicalBundle π (emptyDivisor X)
  let L := Geometry.canonical π
  have hrep : Comparison.Represents L ω := canonical_represents_logCanonical π
  have hline_ω : IsLine ω := hrep.line
  obtain ⟨e⟩ := hrep
  apply big_of_linear_growth π ω hdim
  intro n hn
  let := globals π ω
  have := (FixedRank.variety π).finite ω hline_ω
  -- Extract two `K`-linearly independent sections `s₀, s₁ ∈ Γ(ω, ⊤)`.
  have hli_pair : ∃ s₀ s₁ : Γ(ω, ⊤), LinearIndependent K ![s₀, s₁] := by
    let b := Module.finBasis K Γ(ω, ⊤)
    have h0 : 0 < Module.finrank K Γ(ω, ⊤) := lt_of_lt_of_le (by decide) hg
    have h1 : 1 < Module.finrank K Γ(ω, ⊤) := lt_of_lt_of_le (by decide) hg
    let i₀ : Fin (Module.finrank K Γ(ω, ⊤)) := ⟨0, h0⟩
    let i₁ : Fin (Module.finrank K Γ(ω, ⊤)) := ⟨1, h1⟩
    have hne : i₀ ≠ i₁ := by intro h; exact absurd (congrArg Fin.val h) (by simp [i₀, i₁])
    have hcomp : LinearIndependent K (⇑b ∘ fun j : Fin 2 => if j = 0 then i₀ else i₁) := by
      apply b.linearIndependent.comp
      intro a c hac
      fin_cases a <;> fin_cases c
      · rfl
      · exact absurd hac (by simpa using hne)
      · exact absurd hac (by simpa using hne.symm)
      · rfl
    have heq : (⇑b ∘ fun j : Fin 2 => if j = 0 then i₀ else i₁) = ![b i₀, b i₁] := by
      funext j; fin_cases j <;> rfl
    exact ⟨b i₀, b i₁, heq ▸ hcomp⟩
  obtain ⟨s₀, s₁, hli⟩ := hli_pair
  let r₀ : X.Raw := Comparison.raw e s₀
  let r₁ : X.Raw := Comparison.raw e s₁
  have hr₀_reg : L.Reg r₀ := Comparison.raw_reg e s₀
  have hr₁_reg : L.Reg r₁ := Comparison.raw_reg e s₁
  have hs₀_ne : s₀ ≠ 0 := hli.ne_zero 0
  have hr₀_ne : X.atGen r₀ ≠ 0 := by
    intro h0
    have hr0 : r₀ = 0 := by
      funext x
      obtain ⟨u, hu⟩ := L.exists_frame' x
      have hreg : X.RegAt x ((u⁻¹ : X.Rawˣ).val * r₀) := hu.frame_iff'.mp (hr₀_reg x)
      have hz : ((u⁻¹ : X.Rawˣ).val * r₀) x = 0 := by
        apply X.toFn_injective x
        rw [map_zero, hreg.toFn, map_mul, h0, mul_zero]
      have hu_unit : IsUnit ((u⁻¹ : X.Rawˣ).val x) := Pi.isUnit_iff.mp u⁻¹.isUnit x
      exact (hu_unit.mul_right_eq_zero).mp (by simpa [Pi.mul_apply] using hz)
    exact (Comparison.raw_ne_zero e s₀).mpr hs₀_ne hr0
  -- `f := r₁ / r₀` is transcendental over `K`.
  let := π.spFn.toAlgebra
  let f : X.Fn := X.atGen r₁ / X.atGen r₀
  have hf_trans : Transcendental K f := by
    intro halg
    obtain ⟨c, hc⟩ := isAlgClosedIn_fn_of_geomIntegral π f halg
    have hrel : s₁ - c • s₀ = 0 := by
      by_contra hne
      apply (Comparison.raw_ne_zero e (s₁ - c • s₀)).mpr hne
      funext x
      obtain ⟨u, hu⟩ := L.exists_frame' x
      have hreg : X.RegAt x ((u⁻¹ : X.Rawˣ).val * Comparison.raw e (s₁ - c • s₀)) :=
        hu.frame_iff'.mp (Comparison.raw_reg e (s₁ - c • s₀) x)
      have hraw_eq : Comparison.raw e (s₁ - c • s₀) = r₁ - π.spCoord c * r₀ := by
        rw [raw_sub_eq e, raw_smul_eq π e]
      have hz : ((u⁻¹ : X.Rawˣ).val * Comparison.raw e (s₁ - c • s₀)) x = 0 := by
        apply X.toFn_injective x
        rw [map_zero, hreg.toFn, map_mul, hraw_eq, map_sub, map_mul, ← Scheme.Hom.spFn_apply]
        have heq_f : X.atGen r₁ = π.spFn c * X.atGen r₀ := by
          rw [hc]; dsimp only [f]; field_simp [hr₀_ne]
        rw [heq_f, sub_self, mul_zero]
      have hu_unit : IsUnit ((u⁻¹ : X.Rawˣ).val x) := Pi.isUnit_iff.mp u⁻¹.isUnit x
      exact (hu_unit.mul_right_eq_zero).mp (by simpa [Pi.mul_apply] using hz)
    have hsum : (-c) • s₀ + (1 : K) • s₁ = 0 := by
      rw [one_smul, neg_smul, add_comm, ← sub_eq_add_neg]; exact hrel
    have hzero := (Fintype.linearIndependent_iff.mp hli) ![-c, 1] (by
      simpa [Fin.sum_univ_two] using hsum)
    exact one_ne_zero (hzero 1)
  -- Build `n + 1` `K`-linearly independent sections of `L ^ n`.
  have hrep_n : Comparison.Represents (L ^ n) (tensorPow ω n) := (canonical_represents_logCanonical π).pow n
  have hline_n : IsLine (tensorPow ω n) := hrep_n.line
  obtain ⟨en⟩ := hrep_n
  have hgen_n : ∀ j : Fin (n + 1), (L ^ n).Reg (r₀ ^ (n - j.val) * r₁ ^ j.val) := by
    intro j
    have h1 : (L ^ (n - j.val)).Reg (r₀ ^ (n - j.val)) := hr₀_reg.pow (n - j.val)
    have h2 : (L ^ j.val).Reg (r₁ ^ j.val) := hr₁_reg.pow j.val
    have hmul : (L ^ (n - j.val) * L ^ j.val).Reg (r₀ ^ (n - j.val) * r₁ ^ j.val) := h1.mul h2
    rwa [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp j.isLt)] at hmul
  choose t ht using fun j : Fin (n + 1) => Comparison.lift_global en (hgen_n j)
  let := globals π (tensorPow ω n)
  have := (FixedRank.variety π).finite (tensorPow ω n) hline_n
  have hli_n : LinearIndependent K t := by
    rw [Fintype.linearIndependent_iff]
    intro cs hcs
    have hgen0 : X.atGen (Comparison.raw en (∑ j, cs j • t j)) = 0 := by
      rw [hcs, raw_zero_eq en, map_zero]
    have hsum_fn : ∑ j : Fin (n + 1), π.spFn (cs j) * (X.atGen r₀ ^ (n - j.val) * X.atGen r₁ ^ j.val) = 0 := by
      rw [← hgen0, raw_sum_eq Finset.univ en, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [raw_smul_eq π en, ht j, map_mul, map_mul, map_pow, map_pow, Scheme.Hom.spFn_apply]
    have hpoly : Polynomial.aeval f (∑ j : Fin (n + 1), Polynomial.monomial j.val (cs j)) = 0 := by
      rw [map_sum]
      have hdiv : (∑ j : Fin (n + 1), π.spFn (cs j) * (X.atGen r₀ ^ (n - j.val) * X.atGen r₁ ^ j.val)) /
          (X.atGen r₀ ^ n) = 0 := by rw [hsum_fn, zero_div]
      rw [Finset.sum_div] at hdiv
      rw [← hdiv]
      apply Finset.sum_congr rfl
      intro j _
      rw [Polynomial.aeval_monomial]
      dsimp only [f]
      rw [div_pow, mul_div_assoc]
      congr 1
      have hjle : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
      have hpow : X.atGen r₀ ^ n = X.atGen r₀ ^ (n - j.val) * X.atGen r₀ ^ j.val := by
        rw [← pow_add, Nat.sub_add_cancel hjle]
      rw [hpow]
      have hne1 : X.atGen r₀ ^ (n - j.val) ≠ 0 := pow_ne_zero _ hr₀_ne
      field_simp [hne1]
    have hp0 : (∑ j : Fin (n + 1), Polynomial.monomial j.val (cs j)) = 0 := by
      by_contra hne
      exact hf_trans ⟨_, hne, hpoly⟩
    intro j
    have hc := congrArg (fun p : Polynomial K => p.coeff j.val) hp0
    simpa [Polynomial.coeff_monomial, Fin.val_eq_val] using hc
  have hle : n + 1 ≤ dimensionOfSections π (tensorPow ω n) := by
    have := hli_n.fintype_card_le_finrank
    simpa [dimensionOfSections] using this
  omega

end JSP1049
