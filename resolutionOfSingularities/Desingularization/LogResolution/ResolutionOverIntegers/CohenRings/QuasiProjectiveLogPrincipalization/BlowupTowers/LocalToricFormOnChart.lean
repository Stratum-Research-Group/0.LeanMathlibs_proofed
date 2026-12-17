import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BaseChangedToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.RadiusTorsorChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.ChartPointLocalToricForm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LocalToricForm
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalToricFormCriteria
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
universe u
section
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionNormalizedBlowup Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart
  Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RadiusTorsorChart

theorem isChartPoint_and_isLocalToricForm_of_mem_spec_radiusTorsorChart {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {red : k →+* κ} {ee mt : ℕ} {sb : Fin ee → k} {t : Fin mt → k} {ph : k →+* k} (hW : FrobeniusLiftBase k p κ red sb t ph)
    (hB : ChartAxioms k) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricChartOfPrincipal k) (hToricBaseChange : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartBaseChange k)
    (hBL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocalToricForm.BaseChangedToricChartIsLocallyToric k) {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]
    {A R : Subalgebra k K} (hRA : R ∈ spec A) (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) {g : K} (hpu : ¬ IsUnit (p : k)) (hgR : g ∈ R)
    (hpg : (p : K) ∈ spanIn R {g}) (htg : ∀ i, algebraMap k K (t i) ∈ spanIn R {g})
    (C : LogCoordinates R (spanIn R {g})) (hgn : ¬ IsUnitIn R g)
    {m₁ m₂ : K} (hm₁ : m₁ ∈ R) (hm₁0 : m₁ ≠ 0) (hm₁g : spanIn R {g} ⊆ radicalIn R {m₁})
    (hm₂ : m₂ ∈ R) (hm₂0 : m₂ ≠ 0) (hm₂g : spanIn R {g} ⊆ radicalIn R {m₂}) {r : ℕ} (hr : 0 < r)
    {K' : Type u} [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] {T : K'}
    (htr : Transcendental K T) (hadj : IntermediateField.adjoin K {T} = ⊤) {R' : Subalgebra k K'}
    (hR' : R' ∈ spec (radiusTorsorChart A m₁ m₂ r T)) (hdom : Dominates (comapBase R') R) :
    IsChartPoint R' ∧ IsLocalToricForm (R.map (IsScalarTower.toAlgHom k K K'))
      ((IsScalarTower.toAlgHom k K K') '' boundaryMonoid (fun S => spanIn S {g}) R ∪ {T})
      (fun S => spanIn S {algebraMap K K' g}) R' := by
  have : FaithfulSMul k K' := CubeExtension.faithfulSMul_extensionField (K := K)
  have hloc := (hB.spec_iff.1 hRA).2
  obtain ⟨a₁, -, w₁, hw₁, hm₁e⟩ := C.mono m₁ hm₁ hm₁0 hm₁g
  obtain ⟨a₂, -, w₂, hw₂, hm₂e⟩ := C.mono m₂ hm₂ hm₂0 hm₂g
  change m₁ = w₁ * unitMonomial C.e a₁ at hm₁e
  change m₂ = w₂ * unitMonomial C.e a₂ at hm₂e
  have hwU : IsUnitIn R (w₂ / w₁) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.isUnitIn_div hw₂ hw₁
  classical
  obtain ⟨d, hdA, hdU, hsub⟩ := exists_isUnitIn_subset_away hB hloc {w₂ / w₁, (w₂ / w₁)⁻¹} (by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    exacts [hwU.1, hwU.2.2])
  obtain ⟨hA₀, hspec₀⟩ := hB.away_chart hA hdA hdU.2.1
  have hRA₀ : R ∈ spec (away A d) := by rw [hspec₀]; exact ⟨hRA, hdU⟩
  obtain ⟨A₁, hA₁, hRA₁, hA₀A₁, α, ⟨T₀⟩, hsp⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RadiusTorsorChart.exists_toricChart_at_boundaryPoint hW hE hpu hA₀ hRA₀ hgR hpg htg C hgn
  have hAA₁ : A ≤ A₁ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away A d).trans hA₀A₁
  have hT0 : T ≠ 0 := CubeVariety.ne_zero_of_transcendental htr
  set Tu : K'ˣ := Units.mk0 T hT0 with hTu
  have hTuv : (Tu : K') = T := rfl
  obtain ⟨A', hA'def, hA'c, ⟨T'⟩, hR'A'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RadiusTorsorChart.exists_toricChart_mem_spec_radiusTorsorChart hW hToricBaseChange hpu hA₁ T₀ hRA₁ hAA₁ hm₁e hm₂e hw₁.2.1
    (hA₀A₁ (hsub (by simp))) (hA₀A₁ (hsub (by simp))) hwU.2.1 hr Tu hTuv htr hadj hR' hdom
  have hloc₁ := (hB.spec_iff.1 hRA₁).2
  have hmem : ∀ a ∈ C.Q, unitMonomial C.e a ∈ A₁ := T₀.emem
  obtain ⟨u₁, hu₁, hgu⟩ : ∃ u₁ ∈ R, g = u₁ * unitMonomial C.e α := by
    have : g ∈ spanIn R {g} := (MinimalExponents.mem_spanIn_singleton_iff (R := R)).2 ⟨1, R.one_mem, (one_mul g).symm⟩
    rw [hsp] at this; exact (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 this
  obtain ⟨u₂, hu₂, hαu⟩ : ∃ u₂ ∈ R, unitMonomial C.e α = u₂ * g := by
    have : unitMonomial C.e α ∈ spanIn R {unitMonomial C.e α} :=
      (MinimalExponents.mem_spanIn_singleton_iff (R := R)).2 ⟨1, R.one_mem, (one_mul _).symm⟩
    rw [← hsp] at this; exact (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 this
  have hg0 : g ≠ 0 := by
    intro h0; exact unitMonomial_ne_zero C.e α (by rw [hαu, h0, mul_zero])
  have hu12 : u₁ * u₂ = 1 := by
    have : g = (u₁ * u₂) * g := by rw [mul_assoc, ← hαu, ← hgu]
    exact mul_right_cancel₀ hg0 (this.symm.trans (one_mul g).symm)
  have huU : IsUnitIn R u₁ := ⟨hu₁, left_ne_zero_of_mul_eq_one hu12,
    by rw [inv_eq_of_mul_eq_one_right hu12]; exact hu₂⟩
  have hx : unitMonomial (cubeMonomials C.e Tu) (Fin.append α 0) = algebraMap K K' (unitMonomial C.e α) := by
    rw [← extendByZero_eq_append, unitMonomial_cubeMonomials_extendByZero]
  have huR' : IsUnitIn R' (algebraMap K K' u₁) := ⟨hdom.1 huU.1, by simpa using huU.2.1, by
    rw [← map_inv₀]; exact hdom.1 huU.2.2⟩
  have hspan : spanIn R' {algebraMap K K' g} = spanIn R' {algebraMap K K' (unitMonomial C.e α)} := by
    have e1 : algebraMap K K' g = algebraMap K K' u₁ * algebraMap K K' (unitMonomial C.e α) :=
      (congrArg (algebraMap K K') hgu).trans (map_mul _ _ _)
    have e2 : algebraMap K K' (unitMonomial C.e α) = (algebraMap K K' u₁)⁻¹ * algebraMap K K' g := by
      rw [e1, ← mul_assoc, inv_mul_cancel₀ huR'.2.1, one_mul]
    unfold spanIn; congr 1
    apply le_antisymm
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, e1]
      exact Submodule.smul_mem _ (⟨_, huR'.1⟩ : R') (Submodule.subset_span rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, e2]
      exact Submodule.smul_mem _ (⟨_, huR'.2.2⟩ : R') (Submodule.subset_span rfl)
  have hML := hBL K A₁ p C.Q C.e α Fact.out hpu hA₁ T₀ 1 K' (fun _ => Tu)
    (by rw [algebraicIndependent_unique_type_iff]; exact htr)
    (by
      have : (Set.range fun _ : Fin 1 => ((Tu : K'ˣ) : K')) = {T} := by
        ext x; simp [hTuv, eq_comm]
      rw [this, hadj])
    _ T'.toric (fun q hq => Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _ (extendByZero_mem_adjoinLineMonoid hq))
    T'.αint (cubeMonomials C.e Tu) rfl A' hA'def (fun S => spanIn S {algebraMap K K' g}) R R' hRA₁ hR'A'
    (fun x hx => hdom.1 hx) (by rw [hx]; exact hspan)
  refine ⟨⟨A', hA'c, hR'A'⟩, isLocalToricForm_mono ?_ hML⟩
  have hmemR : ∀ q ∈ C.Q, unitMonomial C.e q ∈ R := fun q hq => hloc₁.1 (hmem q hq)
  have hMo : ∀ q ∈ C.Q, (IsScalarTower.toAlgHom k K K') (unitMonomial C.e q) ∈
      ((IsScalarTower.toAlgHom k K K') '' boundaryMonoid (fun S => spanIn S {g}) R ∪ {T}) := fun q hq =>
    Or.inl ⟨_, unitMonomial_mem_boundaryMonoid (π₁ := fun S => spanIn S {g}) hmemR T₀.αint hsp hq, rfl⟩
  rintro _ ⟨i, rfl⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · obtain ⟨q₁, hq₁, q₂, hq₂, hq⟩ := exists_eq_sub_of_closure_eq_top C.gen (Pi.single i 1)
    have he : ((cubeMonomials C.e Tu (Fin.castAdd 1 i) : K'ˣ) : K') =
        (IsScalarTower.toAlgHom k K K') (unitMonomial C.e q₁) / (IsScalarTower.toAlgHom k K K') (unitMonomial C.e q₂) := by
      simp only [cubeMonomials, Fin.append_left, Units.coe_map, MonoidHom.coe_coe, IsScalarTower.coe_toAlgHom']
      rw [← map_div₀, ← Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions.unitMonomial_sub, ← hq, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions.unitMonomial_single]
    show ((cubeMonomials C.e Tu (Fin.castAdd 1 i) : K'ˣ) : K') ∈ _
    rw [he]
    refine div_mem_laurentMonomials (mem_laurentMonomials_of_mem_closure (Submonoid.subset_closure (hMo q₁ hq₁)))
      (mem_laurentMonomials_of_mem_closure (Submonoid.subset_closure (hMo q₂ hq₂))) ?_
    simpa using unitMonomial_ne_zero C.e q₂
  · have he : ((cubeMonomials C.e Tu (Fin.natAdd C.r i) : K'ˣ) : K') = T := by
      simp only [cubeMonomials, Fin.append_right]; rfl
    show ((cubeMonomials C.e Tu (Fin.natAdd C.r i) : K'ˣ) : K') ∈ _
    rw [he]
    exact mem_laurentMonomials_of_mem_closure (Submonoid.subset_closure (Or.inr rfl))

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LocalToricForm
