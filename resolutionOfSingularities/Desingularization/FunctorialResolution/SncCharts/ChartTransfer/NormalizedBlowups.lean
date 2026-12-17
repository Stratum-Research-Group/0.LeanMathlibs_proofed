import Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.GeneratorQuotients
import Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.IntegralRelations
import Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.BlowupCharts
import Desingularization.FunctorialResolution.FormalTubes.ArcConditions
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.SncCharts.ChartTransfer.RingEquivalences
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
namespace Desingularization.FunctorialResolution.SncCharts.ChartTransfer.NormalizedBlowups
universe u

section

open IsLocalization.Away

theorem _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.hasNormalCrossingsOnNormalizedBlowup_of_blowup (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A] (t : A) (J₂ JA : Ideal A)
    (ht : t ≠ 0) (hJ2 : (J₂ : Set A) ⊆ _root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal JA) (hJA : (JA : Set A) ⊆ _root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal J₂) (hsnc : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup J₂ t) :
    _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup JA t := by
  intro j hj Qp hQt
  by_cases hj0 : j = 0
  · exfalso
    subst hj0
    haveI : Subsingleton (Localization.Away (0 : A)) :=
      IsLocalization.subsingleton (M := Submonoid.powers (0 : A)) ⟨1, pow_one 0⟩
    have h1 : (1 : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart JA 0) ∈ Qp.asIdeal := by
      have : (1 : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart JA 0) = 0 := Subtype.ext (Subsingleton.elim _ _)
      rw [this]; exact Qp.asIdeal.zero_mem
    exact Qp.2.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨x, hx, hxQ⟩ := _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.exists_generator_notMem_prime JA J₂ j hJ2 (hJA hj) Qp.asIdeal
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hxQ
    have : (⟨_, _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.generator_div_mem_normalizedChart JA J₂ j hJ2 hx⟩ : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart JA j) = 0 := Subtype.ext (by simp)
    rw [this]; exact Qp.asIdeal.zero_mem
  have aK0 : ∀ {a : A}, a ≠ 0 → algebraMap A (FractionRing A) a ≠ 0 := fun h =>
    (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 h
  set ιj := _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.awayToFractionRing j hj0 with hιj
  set ιx := _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.awayToFractionRing x hx0 with hιx
  have ej_alg : ∀ a, ιj (algebraMap A _ a) = algebraMap A (FractionRing A) a := _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.awayToFractionRing_algebraMap j hj0
  have ej_inv : ιj (invSelf j) = (algebraMap A (FractionRing A) j)⁻¹ := _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.awayToFractionRing_invSelf j hj0
  have ex_alg : ∀ a, ιx (algebraMap A _ a) = algebraMap A (FractionRing A) a := _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.awayToFractionRing_algebraMap x hx0
  have ex_inv : ιx (invSelf x) = (algebraMap A (FractionRing A) x)⁻¹ := _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.awayToFractionRing_invSelf x hx0
  let N' := (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart JA j).map ιj
  let R' := (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J₂ x).map ιx
  let R₂ := (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart JA j).map ιj
  let eN := Subalgebra.equivMapOfInjective (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart JA j) ιj (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.awayToFractionRing_injective j hj0)
  let eR := Subalgebra.equivMapOfInjective (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J₂ x) ιx (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.awayToFractionRing_injective x hx0)
  let Q : Ideal N' := Qp.asIdeal.comap (eN.symm.toRingEquiv : N' →+* _root_.Desingularization.FunctorialResolution.normalizedBlowupChart JA j)
  have : Q.IsPrime := Ideal.comap_isPrime _ _
  let u := algebraMap A (FractionRing A) x * (algebraMap A (FractionRing A) j)⁻¹
  let v := algebraMap A (FractionRing A) j * (algebraMap A (FractionRing A) x)⁻¹
  have hιu : ιj (algebraMap A _ x * invSelf j) = u := by rw [map_mul, ej_alg, ej_inv]
  have hu : u ∈ N' := hιu ▸ Subalgebra.mem_map.2 ⟨_, _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.generator_div_mem_normalizedChart JA J₂ j hJ2 hx, rfl⟩
  have huQ : (⟨u, hu⟩ : N') ∉ Q := by
    intro h
    apply hxQ
    have e : (⟨u, hu⟩ : N') = eN ⟨_, _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.generator_div_mem_normalizedChart JA J₂ j hJ2 hx⟩ := Subtype.ext hιu.symm
    rw [Ideal.mem_comap, e] at h
    simpa using h
  have huv : u * v = 1 := by
    change algebraMap A (FractionRing A) x * (algebraMap A (FractionRing A) j)⁻¹ *
      (algebraMap A (FractionRing A) j * (algebraMap A (FractionRing A) x)⁻¹) = 1
    field_simp [aK0 hj0, aK0 hx0]
  have h1 : ∀ r ∈ R', ∃ n ∈ N', ∃ k : ℕ, r * u ^ k = n := by
    intro r hr
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hr
    obtain ⟨e, β, hβ, rfl⟩ := _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.exists_blowupChart_representation J₂ hx hy
    refine ⟨ιj (algebraMap A _ β * invSelf j ^ e),
      Subalgebra.mem_map.2 ⟨_, _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.pow_generator_div_mem_normalizedChart JA J₂ j hJ2 e hβ, rfl⟩, e, ?_⟩
    rw [map_mul, map_mul, map_pow, map_pow, ex_alg, ex_inv, ej_alg, ej_inv]
    have hxe : (algebraMap A (FractionRing A) x)⁻¹ ^ e * (algebraMap A (FractionRing A) x) ^ e = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (aK0 hx0), one_pow]
    simp only [u, mul_pow]
    linear_combination (algebraMap A (FractionRing A) β * ((algebraMap A (FractionRing A) j)⁻¹) ^ e) * hxe
  have hIntR' : ∀ b ∈ _root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal J₂, IsIntegral R' (algebraMap A (FractionRing A) b *
      (algebraMap A (FractionRing A) x)⁻¹) := fun b hb =>
    _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.isIntegral_mul_of_mem_integralClosureIdeal R' _ J₂ (fun m c hc => by
      have : ιx (algebraMap A _ c * invSelf x ^ m) ∈ R' := Subalgebra.mem_map.2 ⟨_, _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.pow_generator_mem_blowupChart J₂ x m hc, rfl⟩
      rw [map_mul, map_pow, ex_alg, ex_inv] at this
      exact this) b hb
  have h2 : R₂ ≤ Algebra.adjoin A (insert u {z | IsIntegral R' z}) := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hw
    clear hw
    unfold _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart at hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨b, hb, rfl⟩ := hz
      have e : ιj (algebraMap A _ b * invSelf j) =
          (algebraMap A (FractionRing A) b * (algebraMap A (FractionRing A) x)⁻¹) * u := by
        rw [map_mul, ej_alg, ej_inv]
        simp only [u]
        field_simp [aK0 hj0, aK0 hx0]
      rw [e]
      exact mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (hIntR' b (hJA hb))))
        (Algebra.subset_adjoin (Set.mem_insert _ _))
    | algebraMap r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  have hv : IsIntegral R' v := hIntR' j (hJA hj)
  have h3 : ∀ n ∈ N', IsIntegral R₂ n := by
    intro n hn
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hn
    rw [_root_.Desingularization.FunctorialResolution.normalizedBlowupChart, Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hy
    obtain ⟨p, pm, pe⟩ := hy
    let eB := Subalgebra.equivMapOfInjective (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart JA j) ιj (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.awayToFractionRing_injective j hj0)
    let φ : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart JA j →+* R₂ := eB.toRingEquiv.toRingHom
    refine ⟨p.map φ, pm.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have := congrArg (ιj : Localization.Away j →+* FractionRing A) pe
    rw [map_zero, Polynomial.hom_eval₂] at this
    exact this
  have hsnc' : ∀ (𝔭 : Ideal R') [𝔭.IsPrime], algebraMap A R' t ∈ 𝔭 →
      _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime 𝔭) (Ideal.span {algebraMap R' (Localization.AtPrime 𝔭) (algebraMap A R' t)})
        Fin.elim0 := by
    intro 𝔭 _ h𝔭
    have := hsnc x hx ⟨𝔭.comap (eR.toRingEquiv : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J₂ x →+* R'), Ideal.comap_isPrime _ _⟩ (by
      rw [Ideal.mem_comap]; convert h𝔭 using 1; exact eR.commutes t)
    have h2 := (_root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_comap_ringEquiv_iff eR.toRingEquiv 𝔭 (algebraMap A (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J₂ x) t)).1 this
    have ec : eR.toRingEquiv (algebraMap A (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J₂ x) t) = algebraMap A R' t := eR.commutes t
    rw [ec] at h2
    exact h2
  have ht' : algebraMap A N' t ∈ Q := by
    rw [Ideal.mem_comap]; convert hQt using 1; exact eN.symm.commutes t
  have hcore := _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_of_integral_sandwich R' R₂ N' Q t u v hu huQ huv h1 h2 hv h3 hsnc' ht'
  have hQ : Q.comap (eN.toRingEquiv : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart JA j →+* N') = Qp.asIdeal := by
    ext y; simp [Q, Ideal.mem_comap]
  have ec : eN.toRingEquiv (algebraMap A (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart JA j) t) = algebraMap A N' t := eN.commutes t
  have key := (_root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_comap_ringEquiv_iff eN.toRingEquiv Q (algebraMap A (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart JA j) t)).2 (by rw [ec]; exact hcore)
  exact (_root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_atPrime_congr hQ _).1 key

end

end Desingularization.FunctorialResolution.SncCharts.ChartTransfer.NormalizedBlowups
