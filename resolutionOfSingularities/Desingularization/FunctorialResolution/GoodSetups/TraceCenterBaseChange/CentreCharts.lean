import Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.TraceRadicals
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterDefinitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.SetupOverBase.ChartOverlaps.OverlapSets
namespace Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.CentreCharts
open scoped nonZeroDivisors

universe u

section

noncomputable def _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceProductCenterAlong {R T : Type u} [CommRing R] [CommRing T] {r : ℕ} (IS : Ideal R) (ID : Fin r → Ideal R)
    (I : Ideal R) (σ : R →+* T) : Ideal T :=
  IS.map σ * (∏ D, _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal ((ID D).map σ)) * _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal (I.map σ)

noncomputable def _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceCenterChartIdeal {R : Type u} [CommRing R] (𝔞 IS I : Ideal R) {r : ℕ} (ID : Fin r → Ideal R) (m : ℕ)
    (g : R) : Ideal R :=
  (Ideal.span {algebraMap R (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing R) 𝔞 g) g} ^ m *
    _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceProductCenterAlong IS ID I (algebraMap R (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing R) 𝔞 g))).comap
      (algebraMap R (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing R) 𝔞 g))

lemma _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceCenterIdeal_eq_iInf {R : Type u} [CommRing R] (𝔞 IS I : Ideal R) {r : ℕ} (ID : Fin r → Ideal R) (m : ℕ) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.traceCenterIdeal 𝔞 IS I ID m = ⨅ g ∈ 𝔞, _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceCenterChartIdeal 𝔞 IS I ID m g := rfl

def _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.HasRegularElementAlong {R T : Type u} [CommRing R] [CommRing T] (σ : R →+* T) (X : Ideal R) : Prop :=
  X.FG ∧ (X = ⊥ ∨ ∃ x ∈ X, σ x ∈ T⁰)

private lemma traceIdeal_map_of_flat_along {R T T' : Type u} [CommRing R] [CommRing T] [CommRing T'] {σ : R →+* T} {X : Ideal R}
    (h : _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.HasRegularElementAlong σ X) (ψ : T →+* T') (hψ : ψ.Flat) : (_root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal (X.map σ)).map ψ = _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal (X.map (ψ.comp σ)) := by
  rw [← Ideal.map_map, _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceIdeal_map_of_flat ψ hψ _ (h.1.map σ)]
  rcases h.2 with h0 | ⟨x, hx, hσ⟩
  · exact Or.inl (by rw [h0, Ideal.map_bot])
  · exact Or.inr ⟨σ x, Ideal.mem_map_of_mem σ hx, hσ⟩

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceProductCenterAlong_map {R T T' : Type u} [CommRing R] [CommRing T] [CommRing T'] {r : ℕ} (IS I : Ideal R)
    (ID : Fin r → Ideal R) (σ : R →+* T) (hI : _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.HasRegularElementAlong σ I) (hID : ∀ D, _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.HasRegularElementAlong σ (ID D)) (ψ : T →+* T')
    (hψ : ψ.Flat) : (_root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceProductCenterAlong IS ID I σ).map ψ = _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceProductCenterAlong IS ID I (ψ.comp σ) := by
  unfold _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceProductCenterAlong
  rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_map, traceIdeal_map_of_flat_along hI ψ hψ]
  congr 2
  change Ideal.mapHom ψ (∏ D, _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal ((ID D).map σ)) = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun D _ => traceIdeal_map_of_flat_along (hID D) ψ hψ

lemma _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceProductCenterAlong_comp {R R' T : Type u} [CommRing R] [CommRing R'] [CommRing T] {r : ℕ} (IS I : Ideal R)
    (ID : Fin r → Ideal R) (φ : R →+* R') (σ : R' →+* T) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceProductCenterAlong IS ID I (σ.comp φ) = _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceProductCenterAlong (IS.map φ) (fun D => (ID D).map φ) (I.map φ) σ := by
  unfold _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceProductCenterAlong
  simp only [Ideal.map_map]

variable {R : Type u} [CommRing R]

lemma _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.algebraMap_chart_mem_nonZeroDivisors (𝔞 : Ideal R) (g : R) {x : R} (hx : x ∈ R⁰) :
    algebraMap R (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing R) 𝔞 g) x ∈ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing R) 𝔞 g)⁰ := by
  have hu : IsUnit (algebraMap R (Localization.Away (algebraMap R (FractionRing R) g)) x) := by
    rw [IsScalarTower.algebraMap_apply R (FractionRing R)]
    exact (IsLocalization.map_units (FractionRing R) ⟨x, hx⟩).map
      (algebraMap (FractionRing R) (Localization.Away (algebraMap R (FractionRing R) g)))
  rw [mem_nonZeroDivisors_iff_left]
  intro y hy
  apply Subtype.ext
  have h := congrArg Subtype.val hy
  exact hu.mul_right_eq_zero.mp h

lemma _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.hasRegularElementAlong_chart (𝔞 : Ideal R) (g : R) {X : Ideal R} (h : X.FG ∧ (X = ⊥ ∨ ∃ x ∈ X, x ∈ R⁰)) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.HasRegularElementAlong (algebraMap R (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing R) 𝔞 g)) X :=
  ⟨h.1, h.2.imp id fun ⟨x, hx, hn⟩ => ⟨x, hx, _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.algebraMap_chart_mem_nonZeroDivisors 𝔞 g hn⟩⟩

lemma _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.exists_pow_mul_mem_of_map_away {N : Type u} [CommRing N] (w : N) (L : Ideal N) (X : N)
    (h : algebraMap N (Localization.Away w) X ∈ L.map (algebraMap N (Localization.Away w))) :
    ∃ n : ℕ, w ^ n * X ∈ L := by
  obtain ⟨⟨l, s⟩, hl⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers w) (Localization.Away w)).mp h
  obtain ⟨k, hk⟩ := Submonoid.mem_powers_iff _ _ |>.mp s.2
  rw [← map_mul] at hl
  obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers w) hl
  obtain ⟨j, hj⟩ := Submonoid.mem_powers_iff _ _ |>.mp c.2
  refine ⟨j + k, ?_⟩
  have : w ^ (j + k) * X = (c : N) * ((l : N)) := by
    rw [← hc, ← hj, ← hk, pow_add]; ring
  rw [this]
  exact L.mul_mem_left _ l.2

end

end Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.CentreCharts
