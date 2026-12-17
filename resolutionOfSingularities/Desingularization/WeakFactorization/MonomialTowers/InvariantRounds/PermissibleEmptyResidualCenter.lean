import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.EmptyResidualCenter
import Desingularization.SemistableReduction.SncBlowups.ParameterCoordinates
import Desingularization.WeakFactorization.SchemeModels.RegularBlowupDomination.RegularQuotients
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.SemistableReduction.BirationalAlgebra Classical IsLocalRing

universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K]

theorem monomial_ne_zero_of_logCoord {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (a : Fin C.r → ℕ) : monomial C a ≠ 0 := by
  unfold monomial
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (C.e i).ne_zero

theorem residualExponents_empty_of_one_empty (hN : ResidualExponentsIntrinsic k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} (hin : RoundInput X π II ρ₀)
    {R : Subalgebra k K} (hR : R ∈X) (hne : II R ≠ monomialHull π II R) (P0 P : LogMonomialPresentation π II R) (h0 : residualExponents P0 = ∅) :
    residualExponents P = ∅ := by
  obtain ⟨hS, -, -, hPr, -⟩ := hin
  have hspan := (hN K X π II R P0 P hS hR (hPr R hR) hne).2
  rw [h0, Set.image_empty] at hspan
  by_contra hne'
  obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr hne'
  have hm : monomial P.coordinates b ∈ _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' residualExponents P) :=
    IdealSheaves.subset_spanIn R _ ⟨b, hb, rfl⟩
  rw [← hspan] at hm
  unfold _root_.Desingularization.LogRegularModels.spanIn at hm
  rw [Submodule.span_empty] at hm
  exact monomial_ne_zero_of_logCoord _ b (by simpa using hm)

private theorem spanIn_subset_self_aux {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) :
    _root_.Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact R.mul_mem r.2 hx

private theorem mul_mem_nonUnits_aux {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X) {x y : K} (hx : x ∈ R)
    (hy : y ∈ _root_.Desingularization.LogRegularModels.nonUnits R) :
    x * y ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  apply span_subset_nonunits hX hR (T := {y}) (Set.singleton_subset_iff.mpr hy)
  have h : (⟨x, hx⟩ : R) • y ∈ Submodule.span R ({y} : Set K) :=
    Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  rw [Subalgebra.smul_def, smul_eq_mul] at h
  exact h

theorem empty_residual_center_transverse : EmptyResidualCenterTransverse k := by
  intro K' _ _ X π II ρ₀ hin R hR h1
  obtain ⟨hS, hII, -, -, -⟩ := id hin
  have hV := ChartProperties.normalVarietyProperties k
  have hVar := hS.is_variety
  rw [one_mem_emptyResidualCenter_iff]
  rintro R' hR' hle ⟨-, -, P, hP⟩
  obtain ⟨A, hA, hRA, hAX⟩ := hV.pt hVar hR
  have hAR : A ≤ R := by
    obtain ⟨p, -, hp⟩ := id hRA
    rw [hp]
    intro x hx
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inl hx)
  have hR'A : R' ∈ _root_.Desingularization.LogRegularModels.spec A := hV.chart_mem hVar hAX hR' (hAR.trans hle)
  obtain ⟨S, -, -, -, hSII⟩ := hII A hA hAX
  obtain ⟨Sπ, -, hSπA, -, hSπ⟩ := hS.is_ideal A hA hAX
  have hmon : ∀ a, monomial P.coordinates a ∈ R' := by
    intro a
    by_cases ha : a = 0
    · subst ha
      simp [monomial]
    · have hE : monomial P.coordinates a ∈ _root_.Desingularization.LogRegularModels.nonUnits R' := by
        rw [P.coordinates.maxl]
        apply IdealSheaves.subset_spanIn
        left
        refine ⟨fun i => (a i : ℤ), (P.snc _).mpr fun i => by positivity, ?_, ?_⟩
        · intro h
          apply ha
          funext i
          have := congrFun h i
          simpa using this
        · simp [monomial, Units.coe_prod, Units.val_zpow_eq_zpow_val, zpow_natCast]
      exact hE.1
  have hIInu : II R' ⊆ _root_.Desingularization.LogRegularModels.nonUnits R' := by
    rw [ideal_eq_span_of_residual_empty P hP]
    apply span_subset_nonunits hS hR'
    intro g hg
    simp only [Set.mem_iUnion, Set.mem_image] at hg
    obtain ⟨j, -, a, -, rfl⟩ := hg
    apply mul_mem_nonUnits_aux hS hR' (hmon a)
    rw [P.coordinates.maxl]
    exact IdealSheaves.subset_spanIn _ _ (Or.inr ⟨_, rfl⟩)
  have hIIle : II R ⊆ II R' := by
    rw [hSII R hRA, hSII R' hR'A]
    exact span_mono_ring hle _
  have hπR : π R ⊆ R := by
    rw [hSπ R hRA]
    exact spanIn_subset_self_aux (hSπA.trans fun x hx => hAR hx)
  have hG : {f | ∃ a ∈ π R, ∃ b ∈ _root_.Desingularization.LogRegularModels.pullback X II R, f = a * b} ⊆
      _root_.Desingularization.LogRegularModels.nonUnits R' := by
    rintro f ⟨a, ha, b, hb, rfl⟩
    rw [ideal_pullback_self hS hII hR] at hb
    exact mul_mem_nonUnits_aux hS hR' (hle (hπR ha)) (hIInu (hIIle hb))
  unfold mulIdeal at h1
  have h1' : (1 : K') ∈ _root_.Desingularization.LogRegularModels.nonUnits R' :=
    span_subset_nonunits hS hR' hG (span_mono_ring hle _ h1)
  exact h1'.2 ⟨R'.one_mem, one_ne_zero, by simpa using R'.one_mem⟩

theorem emptyResidualCenterHasCoordinates_of_closed (hZc : EmptyResidualLocusClosed k) (hZg : EmptyResidualLocusDescription k) (hN : ResidualExponentsIntrinsic k) : EmptyResidualCenterHasCoordinates k := by
  intro K' _ _ X π II ρ₀ hin R hR h1 P
  obtain ⟨hS, hII, -, -, -⟩ := id hin
  have hpb : _root_.Desingularization.LogRegularModels.pullback X II R = II R := ideal_pullback_self hS hII hR
  have hZ : R ∈ emptyResidualLocus X π II ρ₀ := (one_notMem_emptyResidualCenter_iff hZc hin hR).mp h1
  obtain ⟨-, ⟨hne, -⟩, P0, hP0⟩ := id hZ
  let Q : LogMonomialPresentation π II R := LogMonomialPresentation.castIdeal hpb P
  have hQ : residualExponents Q = ∅ := residualExponents_empty_of_one_empty hN hin hR hne P0 Q hP0
  have hcen := emptyResidualCenter_eq_span_of_presentation hZg hin hZ Q hQ
  have hhull : monomialHull π (_root_.Desingularization.LogRegularModels.pullback X II) R = monomialHull π II R :=
    monomialHull_congr hpb
  refine Or.inr ⟨Or.inl ?_, ?_⟩
  · rw [hcen, hhull]
    rfl
  · rw [hpb, ideal_eq_span_of_residual_empty Q hQ]
    unfold mulIdeal
    apply span_subset_of_subset_span
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨j, hj, a, ha, rfl⟩ := hx
    apply IdealSheaves.subset_spanIn
    refine ⟨Q.coordinates.y (Q.unit j), ?_, monomial Q.coordinates a, ?_, mul_comm _ _⟩
    · rw [hcen]
      exact IdealSheaves.subset_spanIn _ _ ⟨j, hj, rfl⟩
    · rw [hhull]
      have hj' : _root_.Desingularization.LogRegularModels.spanIn R (monomial Q.coordinates '' Q.size j) = monomialHull π II R := hj
      rw [← hj']
      exact IdealSheaves.subset_spanIn _ _ ⟨a, ha, rfl⟩

theorem top_notMem_emptyResidualLocus {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} (hin : RoundInput X π II ρ₀) :
    (⊤ : Subalgebra k K) ∉ emptyResidualLocus X π II ρ₀ := by
  rintro ⟨-, ⟨hne, -⟩, P, hP⟩
  have hy : ∀ t, P.coordinates.y t = 0 := by
    intro t
    have h1 : P.coordinates.y t ∈ _root_.Desingularization.LogRegularModels.nonUnits (⊤ : Subalgebra k K) := by
      rw [P.coordinates.maxl]
      exact IdealSheaves.subset_spanIn _ _ (Or.inr ⟨t, rfl⟩)
    obtain ⟨-, h2⟩ := h1
    by_contra h0
    exact h2 ⟨Algebra.mem_top, h0, Algebra.mem_top⟩
  have hz : (0 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn (⊤ : Subalgebra k K) ∅ :=
    (Submodule.span _ _).zero_mem
  have hII : II ⊤ ⊆ _root_.Desingularization.LogRegularModels.spanIn (⊤ : Subalgebra k K) ∅ := by
    rw [ideal_eq_span_of_residual_empty P hP]
    apply span_subset_of_subset_span
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨j, -, a, -, rfl⟩ := hx
    simpa [hy] using hz
  have hH : monomialHull π II ⊤ ⊆ _root_.Desingularization.LogRegularModels.spanIn (⊤ : Subalgebra k K) ∅ := by
    unfold monomialHull
    exact Set.biInter_subset_of_mem ⟨Set.empty_subset _, hII⟩
  have h0II : _root_.Desingularization.LogRegularModels.spanIn (⊤ : Subalgebra k K) ∅ ⊆ II ⊤ := by
    intro x hx
    unfold _root_.Desingularization.LogRegularModels.spanIn at hx
    rw [Submodule.span_empty] at hx
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    rw [ideal_eq_span_of_residual_empty P hP]
    exact (Submodule.span _ _).zero_mem
  exact hne (Set.Subset.antisymm ideal_subset_monomialHull (hH.trans h0II))

private theorem localizationAt_mul_mem_aux {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) :
    ∃ c : A, c ∉ p ∧ (c : K) * x ∈ A := by
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  unfold _root_.Desingularization.LogRegularModels.localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨1, h1, by simpa using hx⟩
    · refine ⟨b, hb, ?_⟩
      have hb0 : (b : K) ≠ 0 := by
        intro h
        apply hb
        have : b = 0 := Subtype.ext h
        rw [this]
        exact p.zero_mem
      rw [mul_inv_cancel₀ hb0]
      exact A.one_mem
  | algebraMap r => exact ⟨1, h1, by simpa using A.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c * d, fun h => (hp.mem_or_mem h).elim hc hd, ?_⟩
    have : ((c * d : A) : K) * (x + y) = (d : K) * ((c : K) * x) + (c : K) * ((d : K) * y) := by
      push_cast
      ring
    rw [this]
    exact A.add_mem (A.mul_mem d.2 hcx) (A.mul_mem c.2 hdy)
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c * d, fun h => (hp.mem_or_mem h).elim hc hd, ?_⟩
    have : ((c * d : A) : K) * (x * y) = ((c : K) * x) * ((d : K) * y) := by
      push_cast
      ring
    rw [this]
    exact A.mul_mem hcx hdy

private theorem isNoetherianRing_of_isPoint_aux {R : Subalgebra k K}
    (h : SemistableReduction.BirationalAlgebra.IsPoint R) : IsNoetherianRing R := by
  obtain ⟨A, hA, p, hp, rfl⟩ := h
  haveI : IsNoetherianRing A := isNoetherianRing_of_fg hA.1
  have hle : A ≤ _root_.Desingularization.LogRegularModels.localizationAt A p := by
    intro x hx
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inl hx)
  let ι : A →+* _root_.Desingularization.LogRegularModels.localizationAt A p :=
    (Subalgebra.inclusion hle).toRingHom
  refine (isNoetherianRing_iff_ideal_fg _).mpr fun I => ?_
  have hI : (I.comap ι).map ι = I := by
    refine le_antisymm Ideal.map_comap_le fun x hx => ?_
    obtain ⟨c, hc, hcx⟩ := localizationAt_mul_mem_aux hp x.2
    have hc0 : (c : K) ≠ 0 := by
      intro h0
      apply hc
      have : c = 0 := Subtype.ext h0
      rw [this]
      exact p.zero_mem
    have hcinv : (c : K)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := by
      unfold _root_.Desingularization.LogRegularModels.localizationAt
      exact Algebra.subset_adjoin (Or.inr ⟨c, hc, rfl⟩)
    have hmem : (⟨(c : K) * x, hcx⟩ : A) ∈ I.comap ι := by
      rw [Ideal.mem_comap]
      have : ι ⟨(c : K) * x, hcx⟩ = ⟨c, hle c.2⟩ * x := Subtype.ext rfl
      rw [this]
      exact I.mul_mem_left _ hx
    have hx' : x = ⟨(c : K)⁻¹, hcinv⟩ * ι ⟨(c : K) * x, hcx⟩ := by
      apply Subtype.ext
      change (x : K) = (c : K)⁻¹ * ((c : K) * x)
      rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
    rw [hx']
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hmem)
  rw [← hI]
  exact ((isNoetherianRing_iff_ideal_fg A).mp inferInstance (I.comap ι)).map ι

private theorem mem_ideal_span_iff_coe_mem_spanIn_aux {R : Subalgebra k K} (S : Set R) (x : R) :
    x ∈ Ideal.span S ↔ (x : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R ((↑) '' S) := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem s hs => exact Submodule.subset_span ⟨s, hs, rfl⟩
    | zero => exact (Submodule.span R _).zero_mem
    | add a b _ _ ha hb => exact (Submodule.span R _).add_mem ha hb
    | smul r a _ ha =>
      have : ((r • a : R) : K) = r • (a : K) := rfl
      rw [this]
      exact (Submodule.span R _).smul_mem r ha
  · intro h
    have key : ∀ y : K, y ∈ Submodule.span R (((↑) : R → K) '' S) → ∃ hy : y ∈ R, (⟨y, hy⟩ : R) ∈ Ideal.span S := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨s, hs, rfl⟩ := hy
        exact ⟨s.2, Ideal.subset_span hs⟩
      | zero => exact ⟨R.zero_mem, (Ideal.span S).zero_mem⟩
      | add a b _ _ ha hb =>
        obtain ⟨ha1, ha2⟩ := ha
        obtain ⟨hb1, hb2⟩ := hb
        exact ⟨R.add_mem ha1 hb1, (Ideal.span S).add_mem ha2 hb2⟩
      | smul r a _ ha =>
        obtain ⟨ha1, ha2⟩ := ha
        refine ⟨R.mul_mem r.2 ha1, ?_⟩
        have : (⟨r • a, R.mul_mem r.2 ha1⟩ : R) = r * ⟨a, ha1⟩ := rfl
        rw [this]
        exact (Ideal.span S).mul_mem_left r ha2
    obtain ⟨_, hx⟩ := key _ h
    exact hx

private theorem regular_of_mem_emptyResidualLocus_aux (hZg : EmptyResidualLocusDescription k)
    {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ}
    (hin : RoundInput X π II ρ₀) {R : Subalgebra k K} (hR : R ∈ X) (hZ : R ∈ emptyResidualLocus X π II ρ₀) :
    (idealAt R (emptyResidualCenter X π II ρ₀)).IsPrime ∧
      IsRegularLocalRing (↥R ⧸ idealAt R (emptyResidualCenter X π II ρ₀)) := by
  obtain ⟨hS, -, -, -, -⟩ := id hin
  obtain ⟨-, -, P, hP⟩ := id hZ
  have hX := hS.is_variety
  haveI : IsLocalRing R := Localizations.isLocalSubalgebra_iff_isLocalRing.mp
    (SemistableReduction.SchemeModels.ValuationCenters.isLocalSubalgebra_of_mem hX hR)
  have hpt := NormalizedBlowupModelProperties.isPoint_of_mem_variety hX hR
  haveI : IsNoetherianRing R := isNoetherianRing_of_isPoint_aux hpt
  have hC : SemistableReduction.SingularLocusIdeals.IsSncLogCoord P.coordinates := P.snc
  let z := SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.parameterCoords P.coordinates hC
  have hz : Ideal.span (Set.range z) = maximalIdeal R :=
    SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.span_range_parameterCoords_eq_maximalIdeal P.coordinates hC
  have hdim : ringKrullDim R = ((P.coordinates.r + P.coordinates.c : ℕ) : WithBot ℕ∞) :=
    SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.ringKrullDim_eq_latticeRank_add_numFreeParams
      (LogCharts.LogChartProperties.dimensionFormulaAtPoint k) P.coordinates hpt
  haveI : IsRegularLocalRing R := by
    refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le R ?_
    rw [hdim, ← hz]
    have h1 : (Submodule.span R (Set.range z)).spanFinrank ≤ (Set.range z).ncard :=
      Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range z)
    have h2 : (Set.range z).ncard ≤ P.coordinates.r + P.coordinates.c := by
      rw [← Set.image_univ]
      refine (Set.ncard_image_le Set.finite_univ).trans ?_
      simp [Set.ncard_univ]
    exact_mod_cast h1.trans h2
  let V : Finset (Fin (P.coordinates.r + P.coordinates.c)) :=
    ((hullIndices P).toFinset.image P.unit).map (Fin.natAddEmb P.coordinates.r)
  have hreg := SchemeModels.RegularBlowupDomination.isRegularLocalRing_quotient_span_regularSystem z hz hdim V
  have hzc : ∀ t : Fin P.coordinates.c, ((z (Fin.natAdd P.coordinates.r t) : R) : K) = P.coordinates.y t := by
    intro t
    have := congrFun (SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.coe_comp_parameterCoords P.coordinates hC) (Fin.natAdd P.coordinates.r t)
    simpa using this
  have hY : ((↑) : R → K) '' (z '' (V : Set (Fin (P.coordinates.r + P.coordinates.c)))) =
      (fun j => P.coordinates.y (P.unit j)) '' hullIndices P := by
    ext w
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      simp only [V, Finset.coe_map, Finset.coe_image, Set.coe_toFinset, Set.mem_image] at hv
      obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := hv
      exact ⟨j, hj, (hzc _).symm⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨z (Fin.natAdd P.coordinates.r (P.unit j)), ⟨Fin.natAdd P.coordinates.r (P.unit j), ?_, rfl⟩, hzc _⟩
      simp only [V, Finset.coe_map, Finset.coe_image, Set.coe_toFinset]
      exact ⟨P.unit j, ⟨j, hj, rfl⟩, rfl⟩
  have hcen := emptyResidualCenter_eq_span_of_presentation hZg hin hZ P hP
  have hid : idealAt R (emptyResidualCenter X π II ρ₀) = Ideal.span (z '' (V : Set (Fin (P.coordinates.r + P.coordinates.c)))) := by
    unfold idealAt
    apply le_antisymm
    · rw [Ideal.span_le]
      intro x hx
      have hx' : (x : K) ∈ emptyResidualCenter X π II ρ₀ R := hx
      rw [hcen, ← hY] at hx'
      exact (mem_ideal_span_iff_coe_mem_spanIn_aux _ x).mpr hx'
    · rw [Ideal.span_le]
      intro x hx
      apply Ideal.subset_span
      show (x : K) ∈ emptyResidualCenter X π II ρ₀ R
      rw [hcen, ← hY]
      exact Submodule.subset_span ⟨x, hx, rfl⟩
  rw [hid]
  exact ⟨(Ideal.Quotient.isDomain_iff_prime _).mp inferInstance, hreg⟩

private theorem regularCenter_points_aux (hZc : EmptyResidualLocusClosed k) (hZg : EmptyResidualLocusDescription k)
    {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ}
    (hin : RoundInput X π II ρ₀) :
    ∀ R ∈ X, emptyResidualCenter X π II ρ₀ R ⊆ ↑R ∧ ((1 : K) ∈ emptyResidualCenter X π II ρ₀ R ∨
      (idealAt R (emptyResidualCenter X π II ρ₀)).IsPrime ∧
        IsRegularLocalRing (↥R ⧸ idealAt R (emptyResidualCenter X π II ρ₀))) := by
  intro R hR
  refine ⟨fun f hf => hf.1, ?_⟩
  by_cases h1 : (1 : K) ∈ emptyResidualCenter X π II ρ₀ R
  · exact Or.inl h1
  · exact Or.inr (regular_of_mem_emptyResidualLocus_aux hZg hin hR
      ((one_notMem_emptyResidualCenter_iff hZc hin hR).mp h1))

private theorem permissible_coords_aux (hZc : EmptyResidualLocusClosed k) (hZg : EmptyResidualLocusDescription k)
    {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ}
    (hin : RoundInput X π II ρ₀) :
    ∀ R ∈ X, (1 : K) ∉ emptyResidualCenter X π II ρ₀ R →
      ∃ Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R), (∀ a, a ∈ Cd.Q ↔ ∀ i, 0 ≤ a i) ∧
        ∃ (S : Finset (Fin Cd.r)) (T : Finset (Fin Cd.c)),
          emptyResidualCenter X π II ρ₀ R =
            _root_.Desingularization.LogRegularModels.spanIn R ((fun i => ((Cd.e i : Kˣ) : K)) '' ↑S ∪ Cd.y '' ↑T) := by
  intro R hR h1
  have hZ := (one_notMem_emptyResidualCenter_iff hZc hin hR).mp h1
  obtain ⟨-, -, P, hP⟩ := id hZ
  refine ⟨P.coordinates, P.snc, ∅, (hullIndices P).toFinset.image P.unit, ?_⟩
  rw [emptyResidualCenter_eq_span_of_presentation hZg hin hZ P hP]
  congr 1
  ext w
  simp [Set.mem_image]

private theorem le_localizationAt_aux (A : Subalgebra k K) (p : Ideal A) :
    A ≤ _root_.Desingularization.LogRegularModels.localizationAt A p := by
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  exact Algebra.subset_adjoin (Or.inl hx)

private theorem inv_mem_localizationAt_aux (A : Subalgebra k K) (p : Ideal A) {b : A} (hb : b ∉ p) :
    ((b : K))⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := by
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

private theorem coe_ne_zero_of_notMem_aux {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) :
    (b : K) ≠ 0 := by
  intro h
  apply hb
  have : b = 0 := Subtype.ext h
  rw [this]
  exact p.zero_mem

private theorem localizationAt_mem_spec_aux (A : Subalgebra k K) {q : Ideal A} (hq : q.IsPrime) :
    _root_.Desingularization.LogRegularModels.localizationAt A q ∈ _root_.Desingularization.LogRegularModels.spec A := by
  unfold _root_.Desingularization.LogRegularModels.spec
  exact ⟨q, hq, rfl⟩

private theorem localizationAt_le_aux {A : Subalgebra k K} {p q : Ideal A} (h : q ≤ p) :
    _root_.Desingularization.LogRegularModels.localizationAt A p ≤ _root_.Desingularization.LogRegularModels.localizationAt A q := by
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  apply Algebra.adjoin_le
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · exact Algebra.subset_adjoin (Or.inr ⟨b, fun hq => hb (h hq), rfl⟩)

private theorem isUnitIn_localizationAt_iff_aux {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) (a : A) :
    _root_.Desingularization.LogRegularModels.IsUnitIn (_root_.Desingularization.LogRegularModels.localizationAt A p) (a : K) ↔ a ∉ p := by
  constructor
  · rintro ⟨-, ha0, hinv⟩ hap
    obtain ⟨c, hc, hcx⟩ := localizationAt_mul_mem_aux hp hinv
    apply hc
    have hc' : c = (⟨(c : K) * (a : K)⁻¹, hcx⟩ : A) * a := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul]
      rw [inv_mul_cancel_right₀ ha0]
    rw [hc']
    exact p.mul_mem_left _ hap
  · intro ha
    exact ⟨le_localizationAt_aux A p a.2, coe_ne_zero_of_notMem_aux ha, inv_mem_localizationAt_aux A p ha⟩

private theorem prod_notMem_aux {A : Type*} [CommRing A] {p : Ideal A} (hp : p.IsPrime) {ι : Type*}
    (s : Finset ι) (f : ι → A) (h : ∀ i ∈ s, f i ∉ p) : ∏ i ∈ s, f i ∉ p :=
  Finset.prod_induction f (fun x => x ∉ p)
    (fun a b ha hb hab => (hp.mem_or_mem hab).elim ha hb)
    (fun h1 => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h1)) h

private theorem isCoherentIdeal_emptyResidualCenter_aux (hZc : EmptyResidualLocusClosed k)
    {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ}
    (hin : RoundInput X π II ρ₀) :
    _root_.Desingularization.LogRegularModels.IsCoherentIdeal X (emptyResidualCenter X π II ρ₀) := by
  classical
  obtain ⟨hS, -, -, -, -⟩ := id hin
  have hV := ChartProperties.normalVarietyProperties k
  have hVar := hS.is_variety
  intro A hA hAX
  haveI : IsNoetherianRing A := isNoetherianRing_of_fg hA.1
  let I : Ideal A := ⨅ (q : Ideal A) (_ : q.IsPrime ∧
    _root_.Desingularization.LogRegularModels.localizationAt A q ∈ emptyResidualLocus X π II ρ₀), q
  have hmemI : ∀ a : A, a ∈ I ↔ ∀ q : Ideal A, q.IsPrime →
      _root_.Desingularization.LogRegularModels.localizationAt A q ∈ emptyResidualLocus X π II ρ₀ → a ∈ q := by
    intro a
    simp only [I, Submodule.mem_iInf]
    exact ⟨fun h q hq hL => h q ⟨hq, hL⟩, fun h q hq => h q hq.1 hq.2⟩
  have hApX : ∀ q : Ideal A, q.IsPrime → _root_.Desingularization.LogRegularModels.localizationAt A q ∈ X :=
    fun q hq => hAX (localizationAt_mem_spec_aux A hq)
  
  have hVI : ∀ q : Ideal A, q.IsPrime → I ≤ q →
      _root_.Desingularization.LogRegularModels.localizationAt A q ∈ emptyResidualLocus X π II ρ₀ := by
    intro q hq hIq
    by_contra hnot
    obtain ⟨-, hU⟩ := hZc K X π II ρ₀ hin
    obtain ⟨B, hB, hqB, hBU⟩ := hU _ ⟨hApX q hq, hnot⟩
    have hBq : B ≤ _root_.Desingularization.LogRegularModels.localizationAt A q := by
      obtain ⟨r, -, hr⟩ := id hqB
      rw [hr]
      exact le_localizationAt_aux B r
    obtain ⟨T, hT⟩ := hB.1
    have hden : ∀ b ∈ T, ∃ c : A, c ∉ q ∧ (c : K) * b ∈ A := fun b hb =>
      localizationAt_mul_mem_aux hq (hBq (hT ▸ Algebra.subset_adjoin hb))
    choose! c hcq hcA using hden
    have hgq : (∏ b ∈ T, c b) ∉ q := prod_notMem_aux hq T c hcq
    apply hgq
    apply hIq
    rw [hmemI]
    intro q' hq' hq'L
    by_contra hgq'
    have hcq' : ∀ b ∈ T, c b ∉ q' := by
      intro b hb hcb
      apply hgq'
      obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem c hb
      rw [hd]
      exact q'.mul_mem_right d hcb
    have hBq' : B ≤ _root_.Desingularization.LogRegularModels.localizationAt A q' := by
      rw [← hT]
      apply Algebra.adjoin_le
      intro b hb
      have hc0 : ((c b : A) : K) ≠ 0 := coe_ne_zero_of_notMem_aux (hcq' b hb)
      have hbeq : b = ((c b : A) : K)⁻¹ * (((c b : A) : K) * b) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
      rw [hbeq]
      exact Subalgebra.mul_mem _ (inv_mem_localizationAt_aux A q' (hcq' b hb))
        (le_localizationAt_aux A q' (hcA b hb))
    have hBX : _root_.Desingularization.LogRegularModels.spec B ⊆ X := fun x hx => (hBU hx).1
    exact (hBU (hV.chart_mem hVar hBX (hApX q' hq') hBq')).2 hq'L
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : (I : Submodule A A).FG)
  have hI0 : I ≠ ⊥ := by
    intro hbot
    apply top_notMem_emptyResidualLocus hin
    have hL0 := hVI ⊥ Ideal.isPrime_bot (by rw [hbot])
    have heq : _root_.Desingularization.LogRegularModels.localizationAt A ⊥ = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
      have hb' : (⟨b, hb⟩ : A) ∉ (⊥ : Ideal A) := by
        rw [Ideal.mem_bot]
        intro h
        exact hb0 (congrArg Subtype.val h)
      rw [div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (le_localizationAt_aux A ⊥ ha) (inv_mem_localizationAt_aux A ⊥ hb')
    rwa [heq] at hL0
  refine ⟨(fun a : A => (a : K)) '' (s : Set A), s.finite_toSet.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨a, -, rfl⟩
    exact a.2
  · by_contra hne
    push Not at hne
    apply hI0
    rw [← hs, Submodule.span_eq_bot]
    intro a ha
    exact Subtype.ext (hne _ ⟨a, ha, rfl⟩)
  · rintro R ⟨p, hp, rfl⟩
    have hIspan : ∀ a ∈ I, (a : K) ∈ _root_.Desingularization.LogRegularModels.spanIn
        (_root_.Desingularization.LogRegularModels.localizationAt A p) ((fun a : A => (a : K)) '' (s : Set A)) := by
      intro a ha
      rw [← hs] at ha
      unfold _root_.Desingularization.LogRegularModels.spanIn
      induction ha using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
      | zero => exact (Submodule.span _ _).zero_mem
      | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        have h := Submodule.smul_mem _
          (⟨(r : K), le_localizationAt_aux A p r.2⟩ : _root_.Desingularization.LogRegularModels.localizationAt A p) hx
        simpa [Subalgebra.smul_def] using h
    ext f
    unfold emptyResidualCenter
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hfR, hf⟩
      obtain ⟨c, hcp, hcf⟩ := localizationAt_mul_mem_aux hp hfR
      set a : A := ⟨(c : K) * f, hcf⟩ with ha_def
      have hfin : (I.minimalPrimes).Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing A I
      have hq_ok : ∀ q ∈ I.minimalPrimes, q ≤ p → a ∈ q := by
        intro q hq hqp
        have hqP : q.IsPrime := hq.1.1
        have hqL := hVI q hqP hq.1.2
        have hfn := hf _ (hApX q hqP) (localizationAt_le_aux hqp) hqL
        by_contra haq
        have hu := (isUnitIn_localizationAt_iff_aux hqP a).mpr haq
        have hcu := (isUnitIn_localizationAt_iff_aux hqP c).mpr (fun h => hcp (hqp h))
        apply hfn.2
        have hc0 : (c : K) ≠ 0 := hcu.2.1
        have hfeq : f = (a : K) * ((c : K))⁻¹ := by
          rw [ha_def]
          show f = (c : K) * f * (c : K)⁻¹
          rw [mul_comm (c : K) f, mul_assoc, mul_inv_cancel₀ hc0, mul_one]
        rw [hfeq]
        refine ⟨Subalgebra.mul_mem _ hu.1 hcu.2.2, mul_ne_zero hu.2.1 (inv_ne_zero hc0), ?_⟩
        rw [mul_inv, inv_inv]
        exact Subalgebra.mul_mem _ hu.2.2 hcu.1
      have hchoose : ∀ q ∈ I.minimalPrimes, ¬ q ≤ p → ∃ t : A, t ∈ q ∧ t ∉ p := by
        intro q _ hqp
        exact Set.not_subset.mp hqp
      choose! t ht using hchoose
      let M := hfin.toFinset.filter (fun q => ¬ q ≤ p)
      have hTp : (∏ q ∈ M, t q) ∉ p := by
        apply prod_notMem_aux hp
        intro q hq
        simp only [M, Finset.mem_filter, Set.Finite.mem_toFinset] at hq
        exact (ht q hq.1 hq.2).2
      have hTa : (∏ q ∈ M, t q) * a ∈ I := by
        rw [hmemI]
        intro q' hq' hq'L
        have hIq' : I ≤ q' := fun x hx => (hmemI x).mp hx q' hq' hq'L
        haveI := hq'
        obtain ⟨q, hq, hqq'⟩ := Ideal.exists_minimalPrimes_le hIq'
        by_cases hqp : q ≤ p
        · exact hqq' (q.mul_mem_left _ (hq_ok q hq hqp))
        · have hqM : q ∈ M := by
            simp only [M, Finset.mem_filter, Set.Finite.mem_toFinset]
            exact ⟨hq, hqp⟩
          obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem t hqM
          apply hqq'
          rw [hd, mul_assoc]
          exact q.mul_mem_right _ (ht q hq hqp).1
      have hTc : (∏ q ∈ M, t q) * c ∉ p := fun h => (hp.mem_or_mem h).elim hTp hcp
      have hT0 : (((∏ q ∈ M, t q) * c : A) : K) ≠ 0 := coe_ne_zero_of_notMem_aux hTc
      have hfeq : f = (((∏ q ∈ M, t q) * c : A) : K)⁻¹ * (((∏ q ∈ M, t q) * a : A) : K) := by
        rw [eq_inv_mul_iff_mul_eq₀ hT0, ha_def]
        simp only [MulMemClass.coe_mul]
        ring
      rw [hfeq]
      have h1 := hIspan _ hTa
      unfold _root_.Desingularization.LogRegularModels.spanIn at h1 ⊢
      have h2 := Submodule.smul_mem _
        (⟨_, inv_mem_localizationAt_aux A p hTc⟩ : _root_.Desingularization.LogRegularModels.localizationAt A p) h1
      simpa [Subalgebra.smul_def] using h2
    · intro hf
      have hsub : (fun a : A => (a : K)) '' (s : Set A) ⊆ _root_.Desingularization.LogRegularModels.localizationAt A p := by
        rintro _ ⟨a, -, rfl⟩
        exact le_localizationAt_aux A p a.2
      refine ⟨spanIn_subset_self_aux hsub hf, ?_⟩
      intro R' hR' hle hR'L
      have hAR' : A ≤ R' := (le_localizationAt_aux A p).trans hle
      obtain ⟨q, hq, rfl⟩ := id (hV.chart_mem hVar hAX hR' hAR')
      apply span_subset_nonunits hS hR' _ (span_mono_ring hle _ hf)
      rintro _ ⟨a, has, rfl⟩
      have haI : a ∈ I := hs ▸ Submodule.subset_span has
      refine ⟨le_localizationAt_aux A q a.2, ?_⟩
      rw [isUnitIn_localizationAt_iff_aux hq, not_not]
      exact (hmemI a).mp haI q hq hR'L

theorem emptyResidualCenterPermissible_of_closed (hZc : EmptyResidualLocusClosed k) (hZg : EmptyResidualLocusDescription k) : EmptyResidualCenterPermissible k := by
  intro K' _ _ X π II ρ₀ hin
  exact ⟨⟨isCoherentIdeal_emptyResidualCenter_aux hZc hin, regularCenter_points_aux hZc hZg hin⟩, permissible_coords_aux hZc hZg hin⟩

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
