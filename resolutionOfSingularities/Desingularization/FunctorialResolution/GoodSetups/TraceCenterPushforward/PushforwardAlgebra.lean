import Desingularization.FunctorialResolution.GoodSetups.TraceCenterDefinitions
import Desingularization.FunctorialResolution.SquareRootCharts.TraceIdeals
namespace Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.PushforwardAlgebra
universe u

section

noncomputable def _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceProductCenterAlong {A B : Type u} [CommRing A] [CommRing B] (ψ : A →+* B) {r : ℕ} (IS : Ideal A)
    (ID : Fin r → Ideal A) (I : Ideal A) : Ideal B :=
  IS.map ψ * (∏ D, _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal ((ID D).map ψ)) * _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal (I.map ψ)

private lemma map_traceIdeal_le_ringEquiv {B B' : Type u} [CommRing B] [CommRing B'] (e : B ≃+* B') (J : Ideal B) :
    (_root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal J).map (e : B →+* B') ≤ _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal (J.map (e : B →+* B')) := by
  have hM : nonZeroDivisors B ≤ (nonZeroDivisors B').comap (e : B →+* B') := by
    intro x hx
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_right]
    intro y hy
    have h1 : e.symm y * x = 0 := by
      apply e.injective
      rw [map_mul, RingEquiv.apply_symm_apply, map_zero]
      exact hy
    have h2 := (mem_nonZeroDivisors_iff_right.1 hx) _ h1
    simpa using congrArg e h2
  set φ := IsLocalization.map (M := nonZeroDivisors B) (S := FractionRing B) (FractionRing B')
    (e : B →+* B') hM with hφ
  have hφa : ∀ b, φ (algebraMap B (FractionRing B) b) =
      algebraMap B' (FractionRing B') ((e : B →+* B') b) :=
    fun b => IsLocalization.map_eq _ _
  rw [Ideal.map_le_iff_le_comap, _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal, Ideal.span_le]
  rintro x ⟨a, ha, y, hy, hx⟩
  refine Ideal.subset_span ⟨e a, Ideal.mem_map_of_mem _ ha, φ y, ?_, ?_⟩
  · intro b' hb'
    obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_of_equiv e b').1 hb'
    obtain ⟨c, hc⟩ := hy b hb
    refine ⟨e c, ?_⟩
    have h3 := congrArg φ hc
    rw [map_mul, hφa, hφa] at h3
    exact h3
  · have h3 := congrArg φ hx
    rw [map_mul, hφa, hφa] at h3
    exact h3

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceProductIdeal_eq {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {r : ℕ} (IS : Ideal A)
    (ID : Fin r → Ideal A) (I : Ideal A) : _root_.Desingularization.FunctorialResolution.GoodSetups.traceProductIdeal (B := B) IS ID I = _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceProductCenterAlong (algebraMap A B) IS ID I := rfl

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceIdeal_map_ringEquiv {B B' : Type u} [CommRing B] [CommRing B'] (e : B ≃+* B') (J : Ideal B) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal (J.map (e : B →+* B')) = (_root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal J).map (e : B →+* B') := by
  refine le_antisymm ?_ (map_traceIdeal_le_ringEquiv e J)
  have h := map_traceIdeal_le_ringEquiv e.symm (J.map (e : B →+* B'))
  rw [Ideal.map_map] at h
  have hid : (e.symm : B' →+* B).comp (e : B →+* B') = RingHom.id B := by
    ext b; simp
  rw [hid, Ideal.map_id] at h
  have h2 := Ideal.map_mono (f := (e : B →+* B')) h
  rwa [Ideal.map_map, show (e : B →+* B').comp (e.symm : B' →+* B) = RingHom.id B' by ext b; simp,
    Ideal.map_id] at h2

private lemma ideal_eq_of_subsingleton {C : Type u} [CommRing C] [Subsingleton C] (J K : Ideal C) :
    J = K := by
  ext x
  rw [Subsingleton.elim x 0]
  exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceIdeal_map_localization_away {B C : Type u} [CommRing B] [CommRing C] [IsDomain B] [IsNoetherianRing B] [Algebra B C]
    (g : B) [IsLocalization.Away g C] (J : Ideal B) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal (J.map (algebraMap B C)) = (_root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal J).map (algebraMap B C) := by
  by_cases hg : g = 0
  · have hu : IsUnit (algebraMap B C g) := IsLocalization.Away.algebraMap_isUnit g
    rw [hg, map_zero, isUnit_zero_iff] at hu
    have : Subsingleton C := subsingleton_of_zero_eq_one hu
    exact ideal_eq_of_subsingleton _ _
  · have hle : Submonoid.powers g ≤ nonZeroDivisors B := powers_le_nonZeroDivisors_of_noZeroDivisors hg
    have : IsDomain C := IsLocalization.isDomain_of_le_nonZeroDivisors C hle
    have : Module.Flat B C := IsLocalization.flat C (Submonoid.powers g)
    exact _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal_map_of_flat.{u} B C (IsLocalization.injective C hle) J

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceIdeal_map_of_subsingleton {B C : Type u} [CommRing B] [CommRing C] [Subsingleton C] (φ : B →+* C) (J : Ideal B) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal (J.map φ) = (_root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal J).map φ :=
  ideal_eq_of_subsingleton _ _

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceProductCenterAlong_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] (ψ : A →+* B) (φ : B →+* C)
    (htr : ∀ J : Ideal B, _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal (J.map φ) = (_root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal J).map φ) {r : ℕ} (IS : Ideal A) (ID : Fin r → Ideal A)
    (I : Ideal A) : _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceProductCenterAlong (φ.comp ψ) IS ID I = (_root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceProductCenterAlong ψ IS ID I).map φ := by
  simp only [_root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceProductCenterAlong, Ideal.map_mul, ← Ideal.map_map, htr]
  congr 2
  exact (map_prod (Ideal.mapHom φ) _ _).symm

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.map_eq_span_pow_mul {A C B : Type u} [CommRing A] [CommRing C] [CommRing B] (ψ : A →+* C) (Φ : C →+* B)
    (g : A →+* B) (hc : Φ.comp ψ = g) (K 𝔞 : Ideal A) (J : Ideal C) (m : ℕ)
    (e1 : K.map ψ = (𝔞.map ψ) ^ m * J) (s : B) (h𝔞 : 𝔞.map g = Ideal.span {s}) (Z : Ideal B)
    (hJ : J.map Φ = Z) : K.map g = Ideal.span {s} ^ m * Z := by
  rw [← hc, ← Ideal.map_map, e1, Ideal.map_mul, Ideal.map_pow, Ideal.map_map, hc, h𝔞, hJ]

end

end Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.PushforwardAlgebra
