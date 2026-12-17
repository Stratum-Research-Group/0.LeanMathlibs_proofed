import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.KaehlerDifferentialPBasisQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UnramifiedChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CoordinateIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.SpanAway
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace UnramifiedChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart (HasWeight weightZeroPart InvariantChartSetting positiveOrthant)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators (mem_weightZeroPart_iff weightZeroPart_le hasWeight_mul hasWeight_pow hasWeight_inv hasWeight_congr hasWeight_algebraMap weightZeroPart_mono finiteType_weightZeroPart isLocalization_away
  mem_span_of_le isUnitIn_zpow)

universe u

section
variable {Λ K' K'' : Type u} [CommRing Λ] [Field K'] [Algebra Λ K'] [Field K''] [Algebra Λ K''] [Algebra K' K'']
  [IsScalarTower Λ K' K'']
variable {p ee : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra Λ K''} {r : ℕ} {f : K'}
  (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousCoordinates (K' := K') p ee T E r f)

theorem weightZeroPart_le_away (s : K'') : weightZeroPart (K' := K') E ≤ weightZeroPart (K' := K') (away E s) :=
  weightZeroPart_mono (K' := K') (T := (1 : K'')) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.le_away E s)

theorem inv_mem_weightZeroPart_away {s1 : K''} (hs1 : s1 ∈ weightZeroPart (K' := K') E) : s1⁻¹ ∈ weightZeroPart (K' := K') (away E s1) :=
  (mem_weightZeroPart_iff (T := (1 : K''))).2 ⟨Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.inv_mem_away E s1,
    hasWeight_congr (by simp) (hasWeight_inv ((mem_weightZeroPart_iff (T := (1 : K''))).1 hs1).2)⟩

theorem exists_pow_mul_mem_weightZeroPart [FaithfulSMul Λ K''] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hT : T ≠ 0) {s1 : K''} (hs1 : s1 ∈ weightZeroPart (K' := K') E)
    (hs10 : s1 ≠ 0) {x : K''} (hx : x ∈ weightZeroPart (K' := K') (away E s1)) : ∃ k : ℕ, s1 ^ k * x ∈ weightZeroPart (K' := K') E := by
  obtain ⟨hxE, hxw⟩ := (mem_weightZeroPart_iff (T := T)).1 hx
  obtain ⟨hs1E, hs1w⟩ := (mem_weightZeroPart_iff (T := T)).1 hs1
  obtain ⟨k, hk⟩ := (hB.mem_away hs1E hs10).1 hxE
  exact ⟨k, (mem_weightZeroPart_iff (T := T)).2 ⟨hk, hasWeight_congr (by ring) (hasWeight_mul hT (hasWeight_pow hs1w k) hxw)⟩⟩

def saturatedCoordinateIdeal [FaithfulSMul Λ K''] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hT : T ≠ 0) {s1 : K''} (hs1 : s1 ∈ weightZeroPart (K' := K') E)
    (hs10 : s1 ≠ 0) : Ideal (weightZeroPart (K' := K') (away E s1)) where
  carrier := {a | ∃ n : ℕ, s1 ^ n * (a : K'') ∈ coordinateIdealSet H}
  add_mem' := by
    intro a b ha hb
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hb
    refine ⟨n + m, ?_⟩
    have hs1E := weightZeroPart_le (K' := K') E hs1
    have e : s1 ^ (n + m) * ((a + b : weightZeroPart (K' := K') (away E s1)) : K'') =
        s1 ^ m * (s1 ^ n * a) + s1 ^ n * (s1 ^ m * b) := by push_cast; ring
    rw [e]
    exact (Submodule.span E (Set.range H.x ∪ Set.range H.y)).add_mem (mul_mem_coordinateIdealSet H (E.pow_mem hs1E m) hn)
      (mul_mem_coordinateIdealSet H (E.pow_mem hs1E n) hm)
  zero_mem' := ⟨0, by
    simp only [pow_zero, one_mul, ZeroMemClass.coe_zero]
    exact (Submodule.span E (Set.range H.x ∪ Set.range H.y)).zero_mem⟩
  smul_mem' := by
    intro c a ha
    obtain ⟨n, hn⟩ := ha
    obtain ⟨k, hk⟩ := exists_pow_mul_mem_weightZeroPart hB hT hs1 hs10 c.2
    refine ⟨k + n, ?_⟩
    have e : s1 ^ (k + n) * ((c • a : weightZeroPart (K' := K') (away E s1)) : K'') = (s1 ^ k * c) * (s1 ^ n * a) := by
      rw [smul_eq_mul, Subalgebra.coe_mul]; ring
    rw [e]; exact mul_mem_coordinateIdealSet H (weightZeroPart_le (K' := K') E hk) hn

theorem saturatedCoordinateIdeal_isMaximal [FaithfulSMul Λ K''] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hT : T ≠ 0) {s1 : K''} (hs1 : s1 ∈ weightZeroPart (K' := K') E)
    (hs10 : s1 ≠ 0) (hs1m : s1 ∉ coordinateIdealSet H) : (saturatedCoordinateIdeal H hB hT hs1 hs10).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, fun J x hJ hx hxJ => ?_⟩
  · rintro ⟨n, hn⟩
    exact pow_notMem_coordinateIdealSet H hs1 hs1m n (by simpa using hn)
  obtain ⟨k, hk⟩ := exists_pow_mul_mem_weightZeroPart hB hT hs1 hs10 x.2
  have hbm : s1 ^ k * (x : K'') ∉ coordinateIdealSet H := fun h => hx ⟨k, h⟩
  obtain ⟨c, hc, hbc⟩ := H.max0 _ hk hbm
  have hcA : s1 ^ k * c ∈ weightZeroPart (K' := K') (away E s1) :=
    (weightZeroPart (K' := K') (away E s1)).mul_mem ((weightZeroPart (K' := K') (away E s1)).pow_mem (weightZeroPart_le_away s1 hs1) k)
      (weightZeroPart_le_away s1 hc)
  have hz : x * ⟨s1 ^ k * c, hcA⟩ - 1 ∈ saturatedCoordinateIdeal H hB hT hs1 hs10 := by
    refine ⟨0, ?_⟩
    rw [pow_zero, one_mul]
    push_cast
    have e : (x : K'') * (s1 ^ k * c) - 1 = s1 ^ k * x * c - 1 := by ring
    rw [e]; exact hbc
  have h1 := J.sub_mem (J.mul_mem_right (⟨s1 ^ k * c, hcA⟩ : weightZeroPart (K' := K') (away E s1)) hxJ) (hJ hz)
  rwa [sub_sub_cancel] at h1

theorem weightZeroMonomialsInIdeal_subset_weightZeroPart_away (hT : T ≠ 0) (s1 : K'') : weightZeroMonomialsInIdeal H ⊆ weightZeroPart (K' := K') (away E s1) := by
  rintro g ⟨b, hb, hw, rfl, -⟩
  exact (mem_weightZeroPart_iff (T := T)).2 ⟨character_mem H (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.le_away E s1) hb, hasWeight_congr hw (hasWeight_character H hT b)⟩

theorem span_weightZeroMonomialsInIdeal_eq_saturatedCoordinateIdeal [FaithfulSMul Λ K''] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) {c : K'} (hTS : InvariantChartSetting p T E r c f) {s1 : K''}
    (hs1 : s1 ∈ weightZeroPart (K' := K') E) (hs10 : s1 ≠ 0) (hgen : IsGeneratedByMonomials H (away E s1)) :
    Ideal.span {a : weightZeroPart (K' := K') (away E s1) | (a : K'') ∈ weightZeroMonomialsInIdeal H} =
      saturatedCoordinateIdeal H hB (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.ne_zero_of_transcendental hTS.tr) hs1 hs10 := by
  have hT := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.ne_zero_of_transcendental hTS.tr
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro a ⟨b, -, -, hab, hbm⟩
    show ∃ n : ℕ, s1 ^ n * (a : K'') ∈ coordinateIdealSet H
    exact ⟨0, by rw [pow_zero, one_mul, hab]; exact hbm⟩
  · intro a ha
    obtain ⟨n, hn⟩ := ha
    obtain ⟨k, hk⟩ := exists_pow_mul_mem_weightZeroPart hB hT hs1 hs10 a.2
    have hb0 : s1 ^ n * (s1 ^ k * a) ∈ weightZeroPart (K' := K') E :=
      (weightZeroPart (K' := K') E).mul_mem ((weightZeroPart (K' := K') E).pow_mem hs1 n) hk
    have hbm : s1 ^ n * (s1 ^ k * a) ∈ coordinateIdealSet H := by
      rw [mul_left_comm]; exact mul_mem_coordinateIdealSet H (E.pow_mem (weightZeroPart_le (K' := K') E hs1) k) hn
    obtain ⟨m, hm⟩ := exists_pow_mul_mem_span_weightZeroMonomialsInIdeal H hB hTS.tr hTS.inv hs1 hs10 hgen hb0 hbm
    have hm' := mem_span_of_le (weightZeroPart_le_away s1) hm
    obtain ⟨z, hz, hze⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.exists_mem_ideal_span_of_mem_span (weightZeroMonomialsInIdeal_subset_weightZeroPart_away H hT s1) hm'
    have e : a = ⟨s1⁻¹, inv_mem_weightZeroPart_away hs1⟩ ^ (m + n + k) * z := by
      apply Subtype.ext
      push_cast
      rw [hze, show s1 ^ m * (s1 ^ n * (s1 ^ k * (a : K''))) = s1 ^ (m + n + k) * a by ring, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ hs10, one_pow, one_mul]
    rw [e]; exact Ideal.mul_mem_left _ _ hz

theorem mem_coordinateIdealSet_of_numBoundaryCoords_ne_zero (hs : H.s ≠ 0) : algebraMap K' K'' f ∈ coordinateIdealSet H := by
  have hf := H.f_eq
  rw [← character_mk_zero] at hf
  set i0 : Fin H.s := ⟨0, Nat.pos_of_ne_zero hs⟩
  have hsplit : ((H.a₀, 0, H.b₀) : Desingularization.LogResolution.Torification.ExponentLattice H.s H.cc) = singleExponentX H i0 + (H.a₀ - Pi.single i0 (1 : ℤ), 0, H.b₀) := by
    simp [singleExponentX]
  have hq : ((H.a₀ - Pi.single i0 (1 : ℤ), 0, H.b₀) : Desingularization.LogResolution.Torification.ExponentLattice H.s H.cc) ∈ Desingularization.LogResolution.Torification.extendedMonoid (positiveOrthant H.s) H.cc := by
    refine ⟨fun i => ?_, fun j => le_refl 0⟩
    have := H.a₀_pos i
    show (0 : ℤ) ≤ H.a₀ i - (Pi.single i0 (1 : ℤ) : Fin H.s → ℤ) i
    rw [Pi.single_apply]
    split_ifs <;> omega
  have hP : character H (H.a₀, 0, H.b₀) ∈ coordinateIdealSet H := by
    rw [hsplit, character_add, character_singleExponentX, mul_comm]
    exact mul_mem_coordinateIdealSet H (character_mem H le_rfl hq) (coordinates_mem_coordinateIdealSet H (Sum.inl i0))
  have hne := character_ne_zero H (H.a₀, 0, H.b₀)
  rw [← div_mul_cancel₀ (algebraMap K' K'' f) hne]
  exact mul_mem_coordinateIdealSet H hf.1 hP

theorem inv_mem_of_numBoundaryCoords_eq_zero (hs : H.s = 0) : (algebraMap K' K'' f)⁻¹ ∈ E := by
  have hf := H.f_eq
  haveI : IsEmpty (Fin H.s) := by rw [hs]; infer_instance
  rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at hf
  have hν := isUnitIn_zpow H.ν_unit H.b₀
  have e : (algebraMap K' K'' f)⁻¹ = (algebraMap K' K'' f / H.ν ^ H.b₀)⁻¹ * (H.ν ^ H.b₀)⁻¹ := by
    rw [inv_div, div_mul_eq_mul_div, mul_inv_cancel₀ hν.2.1, one_div]
  rw [e]; exact E.mul_mem hf.2.2 hν.2.2

theorem div_mem_of_forall_mem_spanIn [FaithfulSMul Λ K''] {x F : K''} (hF : F ≠ 0) (h : ∀ R ∈ spec E, x ∈ spanIn R {F}) :
    x / F ∈ E :=
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices.mem_of_forall_mem_spec fun R hR => by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h R hR)
    rw [← ha, Subalgebra.smul_def, smul_eq_mul, mul_div_assoc, div_self hF, mul_one]; exact a.2

theorem mem_weightZeroPart_away {c : K'} (hTS : InvariantChartSetting p T E r c f) (s1 : K'') : algebraMap K' K'' f ∈ weightZeroPart (K' := K') (away E s1) :=
  weightZeroPart_le_away s1 ((mem_weightZeroPart_iff (T := T)).2 ⟨hTS.f_mem, hasWeight_algebraMap f⟩)

theorem algebraMap_mem_span_of_map_eq_zero [FaithfulSMul Λ K''] {κ : Type u} [Field κ] [CharP κ p] [IsLocalRing Λ] {red : Λ →+* κ} {m : ℕ}
    {sb : Fin ee → Λ} {t : Fin m → Λ} {ph : Λ →+* Λ} (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red sb t ph) {c : K'}
    (hTS : InvariantChartSetting p T E r c f) (hNn : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.ParametersInBoundaryIdeal t E f) (s1 : K'') :
    ∀ l, red l = 0 → algebraMap Λ (weightZeroPart (K' := K') (away E s1)) l ∈ Ideal.span {⟨_, mem_weightZeroPart_away hTS s1⟩} := by
  have hf0 : algebraMap K' K'' f ≠ 0 := fun h => hTS.f_ne ((map_eq_zero_iff _ (algebraMap K' K'').injective).1 h)
  have key : ∀ g0 : Λ, algebraMap Λ K'' g0 / algebraMap K' K'' f ∈ E →
      algebraMap Λ (weightZeroPart (K' := K') (away E s1)) g0 ∈ Ideal.span {⟨_, mem_weightZeroPart_away hTS s1⟩} := by
    intro g0 hg0
    have hq : algebraMap Λ K'' g0 / algebraMap K' K'' f ∈ weightZeroPart (K' := K') (away E s1) := by
      refine weightZeroPart_le_away s1 ((mem_weightZeroPart_iff (T := T)).2 ⟨hg0, ?_⟩)
      have e : algebraMap Λ K'' g0 / algebraMap K' K'' f = algebraMap K' K'' (algebraMap Λ K' g0 / f) := by
        rw [map_div₀, ← IsScalarTower.algebraMap_apply Λ K' K'' g0]
      rw [e]; exact hasWeight_algebraMap _
    refine Ideal.mem_span_singleton'.2 ⟨⟨_, hq⟩, Subtype.ext ?_⟩
    show algebraMap Λ K'' g0 / algebraMap K' K'' f * algebraMap K' K'' f = algebraMap Λ K'' g0
    exact div_mul_cancel₀ _ hf0
  have hle : Ideal.span (insert (p : Λ) (Set.range t)) ≤
      (Ideal.span {(⟨_, mem_weightZeroPart_away hTS s1⟩ : weightZeroPart (K' := K') (away E s1))}).comap (algebraMap Λ _) := by
    rw [Ideal.span_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · refine key _ (div_mem_of_forall_mem_spanIn hf0 fun R hR => ?_)
      rw [map_natCast]; exact hTS.p_mem R hR
    · exact key _ (div_mem_of_forall_mem_spanIn hf0 fun R hR => hNn R hR i)
  intro l hl
  have h1 : l ∈ IsLocalRing.maximalIdeal Λ := by rw [← hFrobeniusLiftBase.red_ker]; exact hl
  rw [hFrobeniusLiftBase.maxl] at h1
  exact hle h1

theorem finiteType_weightZeroPart_away [FaithfulSMul Λ K'] [FaithfulSMul Λ K''] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) {c : K'} (hTS : InvariantChartSetting p T E r c f)
    {s1 : K''} (hs1 : s1 ∈ weightZeroPart (K' := K') E) (hs10 : s1 ≠ 0) :
    Algebra.FiniteType Λ (weightZeroPart (K' := K') (away E s1)) := by
  have hT := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.ne_zero_of_transcendental hTS.tr
  haveI : Algebra.FiniteType Λ (weightZeroPart (K' := K') E) := finiteType_weightZeroPart hB hTS
  have hBC : weightZeroPart (K' := K') E ≤ weightZeroPart (K' := K') (away E s1) := weightZeroPart_le_away s1
  letI : Algebra (weightZeroPart (K' := K') E) (weightZeroPart (K' := K') (away E s1)) := (Subalgebra.inclusion hBC).toRingHom.toAlgebra
  haveI : IsScalarTower Λ (weightZeroPart (K' := K') E) (weightZeroPart (K' := K') (away E s1)) :=
    IsScalarTower.of_algebraMap_eq fun x => rfl
  haveI := isLocalization_away hB hT hs1 hs10 hBC
  haveI : Algebra.FiniteType (weightZeroPart (K' := K') E) (weightZeroPart (K' := K') (away E s1)) :=
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (⟨s1, hs1⟩ : weightZeroPart (K' := K') E)) _
  exact Algebra.FiniteType.trans (S := weightZeroPart (K' := K') E) inferInstance inferInstance

end
end UnramifiedChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
