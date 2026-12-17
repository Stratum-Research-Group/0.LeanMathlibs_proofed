import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.LocalGeneratorsIdealSheaf
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.StalkSubalgebraRegularity
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.IdealGermsAndPullback
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
namespace SimpleNormalCrossingsStalks
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem stalkToField_stalkSpecializes {x' x : S} (h : x' ⤳ x) (a : S.presheaf.stalk x) :
    VarietyCharts.stalkToField M x' ((S.presheaf.stalkSpecializes h).hom a) = VarietyCharts.stalkToField M x a := by
  simp only [VarietyCharts.stalkToField, RingHom.comp_apply]
  exact congrArg M.φ (TopCat.Presheaf.stalkSpecializes_comp_apply S.presheaf _ h a)

theorem stalkSubalgebra_le_of_specializes {x' x : S} (h : x' ⤳ x) : M.stalkSubalgebra x ≤ M.stalkSubalgebra x' := by
  intro y hy
  rw [VarietyCharts.stalkSubalgebra_eq_stalkImage] at hy ⊢
  obtain ⟨a, rfl⟩ := hy
  exact ⟨_, stalkToField_stalkSpecializes M h a⟩

theorem coe_stalkEquiv (x : S) (a : S.presheaf.stalk x) : (VarietyCharts.stalkEquiv M x a : K) = VarietyCharts.stalkToField M x a := rfl

theorem isUnit_iff_isUnitIn_stalkToField (x : S) (a : S.presheaf.stalk x) : IsUnit a ↔ IsUnitIn (M.stalkSubalgebra x) (VarietyCharts.stalkToField M x a) := by
  rw [← coe_stalkEquiv, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isUnitIn_iff_isUnit]
  exact (isUnit_map_iff (VarietyCharts.stalkEquiv M x) a).symm

theorem isLocalRing_stalkSubalgebra (x : S) : IsLocalRing (M.stalkSubalgebra x) :=
  IsLocalRing.of_surjective' (VarietyCharts.stalkEquiv M x).toRingHom (VarietyCharts.stalkEquiv M x).surjective

theorem isLocalSubalgebra_stalkSubalgebra (x : S) : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra (M.stalkSubalgebra x) :=
  Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isLocalSubalgebra_iff_isLocalRing.2 (isLocalRing_stalkSubalgebra M x)

theorem one_mem_idealOfSheaf_iff_isUnitIn (hPL : ModelPointIsLocal k) (hDU : ModelPointDominatedUnique k) (I : S.IdealSheafData) {x x' : S} (hx : x' ⤳ x)
    {S₂ : Scheme.{u}} [IsIntegral S₂] (M₂ : FunctionFieldModel S₂ k K) {w w' : S₂} (hw : w' ⤳ w)
    (hd : Dominates (M₂.stalkSubalgebra w) (M.stalkSubalgebra x)) (hd' : Dominates (M₂.stalkSubalgebra w') (M.stalkSubalgebra x')) {g : K} (hg : g ∈ M₂.stalkSubalgebra w)
    (hrad : radicalIn (M₂.stalkSubalgebra w) (pullback M.space (M.idealOfSheaf I) (M₂.stalkSubalgebra w)) = radicalIn (M₂.stalkSubalgebra w) {g}) :
    (1 : K) ∈ M.idealOfSheaf I (M.stalkSubalgebra x') ↔ IsUnitIn (M₂.stalkSubalgebra w') g := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let V' : S.affineOpens := ⟨V, hV⟩
  have hxV' : x ∈ (V' : S.Opens) := hxV
  have hx'V : x' ∈ (V' : S.Opens) := hx.mem_open V.isOpen hxV
  let T := VarietyCharts.sectionsToField M (V' : S.Opens) (VarietyCharts.genericPoint_mem hxV') '' (I.ideal V' : Set Γ(S, (V' : S.Opens)))
  have hTx : M.idealOfSheaf I (M.stalkSubalgebra x) = spanIn (M.stalkSubalgebra x) T := VarietyCharts.idealOfSheaf_stalkSubalgebra M I V' x hxV'
  have hTx' : M.idealOfSheaf I (M.stalkSubalgebra x') = spanIn (M.stalkSubalgebra x') T := VarietyCharts.idealOfSheaf_stalkSubalgebra M I V' x' hx'V
  have hTs : ∀ y : S, (hy : y ∈ (V' : S.Opens)) → T ⊆ M.stalkSubalgebra y := by
    rintro y hy _ ⟨a, -, rfl⟩
    have e := VarietyCharts.stalkToField_germ M (V' : S.Opens) y hy a
    rw [← e, VarietyCharts.stalkSubalgebra_eq_stalkImage]
    exact ⟨_, rfl⟩
  have hRR : M₂.stalkSubalgebra w ≤ M₂.stalkSubalgebra w' := stalkSubalgebra_le_of_specializes M₂ hw
  have hPR : pullback M.space (M.idealOfSheaf I) (M₂.stalkSubalgebra w) = spanIn (M₂.stalkSubalgebra w) T := by
    rw [NormalizedBlowupModels.pullback_eq_spanIn_of_dominates M hDU (hPL K S₂ M₂ w) hd, hTx, NormalizedBlowupModels.spanIn_spanIn_of_le hd.1]
  constructor
  · intro h1
    rw [hTx'] at h1
    have h1' : (1 : K) ∈ spanIn (M₂.stalkSubalgebra w') T := NormalizedBlowupModels.spanIn_subset_spanIn_of_le hd'.1 T h1
    by_contra hU
    have hTNonUnits : T ⊆ nonUnitsIn (M₂.stalkSubalgebra w') := by
      intro t ht
      have htR : t ∈ M₂.stalkSubalgebra w := hd.1 (hTs x hxV' ht)
      have htrad : t ∈ radicalIn (M₂.stalkSubalgebra w) {g} := by
        rw [← hrad]
        exact ⟨htR, 1, by rw [pow_one, hPR]; exact VarietyCharts.mem_spanIn_of_mem (VarietyCharts.mem_spanIn_of_mem ht)⟩
      obtain ⟨-, n, hn⟩ := htrad
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hn
      refine ⟨hRR htR, fun htu => hU ?_⟩
      have hu1 := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isUnitIn_iff_isUnit (⟨t, hRR htR⟩ : M₂.stalkSubalgebra w')).1 htu
      have hu2 := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isUnitIn_iff_isUnit ((⟨t, hRR htR⟩ : M₂.stalkSubalgebra w') ^ n)).2 (hu1.pow n)
      have hpow : IsUnitIn (M₂.stalkSubalgebra w') (t ^ n) := by simpa using hu2
      rw [← hr, Subalgebra.smul_def, smul_eq_mul, mul_comm] at hpow
      exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.of_mul_left hpow (hRR hg) (hRR r.2)
    have h2 : (1 : K) ∈ spanIn (M₂.stalkSubalgebra w') (nonUnitsIn (M₂.stalkSubalgebra w')) := Submodule.span_mono hTNonUnits h1'
    rw [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.spanIn_nonUnitsIn_eq_self (isLocalSubalgebra_stalkSubalgebra M₂ w')] at h2
    exact h2.2 (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isUnitIn_one _)
  · intro hu
    have hgrad : g ∈ radicalIn (M₂.stalkSubalgebra w) (pullback M.space (M.idealOfSheaf I) (M₂.stalkSubalgebra w)) := by
      rw [hrad]; exact ⟨hg, 1, by rw [pow_one]; exact VarietyCharts.mem_spanIn_of_mem rfl⟩
    obtain ⟨-, n, hn⟩ := hgrad
    rw [hPR, NormalizedBlowupModels.spanIn_spanIn_of_le le_rfl] at hn
    have hn' : g ^ n ∈ spanIn (M₂.stalkSubalgebra w') T := NormalizedBlowupModels.spanIn_subset_spanIn_of_le hRR T hn
    have h1 : (1 : K) ∈ spanIn (M₂.stalkSubalgebra w') T := by
      have hinv : (g ^ n)⁻¹ ∈ M₂.stalkSubalgebra w' := by rw [← inv_pow]; exact pow_mem hu.2.2 n
      have := VarietyCharts.mul_mem_spanIn hinv hn'
      rwa [inv_mul_cancel₀ (pow_ne_zero n hu.2.1)] at this
    rw [hTx']
    exact NormalizedBlowupModels.one_mem_spanIn_of_one_mem_spanIn_spanIn hd' (hPL K S₂ M₂ w') (hTs x' hx'V)
      (Submodule.span_mono (fun t ht => VarietyCharts.mem_spanIn_of_mem ht) h1)
end SimpleNormalCrossingsStalks
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
