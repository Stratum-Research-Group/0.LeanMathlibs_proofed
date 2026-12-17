import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.Presentations
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorClasses

universe u

section

variable {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}

section

variable {S : Type u} [CommRing S] {g : S} {m : Q → S}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation Q g m) (q : Q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid g :=
  ⟨Associates.mk (m q), by
    obtain ⟨n, hn⟩ := D.dvd_pow q
    exact ⟨n, by rw [← Associates.mk_pow]; exact Associates.mk_dvd_mk.mpr hn⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_val (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation Q g m) (q : Q) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass D q).1 = Associates.mk (m q) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_add (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation Q g m) (a b : Q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass D (a + b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass D a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass D b := by
  apply Subtype.ext
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_val, D.map_add_eq_mul, Associates.mk_mul_mk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_zero (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation Q g m) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass D 0 = 1 := by
  apply Subtype.ext
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_val, D.map_zero_eq_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_surjective (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation Q g m) (z : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid g) : ∃ q, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass D q = z := by
  obtain ⟨w, n, hw⟩ := z
  obtain ⟨a, rfl⟩ := Associates.mk_surjective w
  rw [← Associates.mk_pow, Associates.mk_dvd_mk] at hw
  obtain ⟨q, hq⟩ := D.exists_associated a ⟨n, hw⟩
  exact ⟨q, Subtype.ext (Associates.mk_eq_mk_iff_associated.mpr hq.symm)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_eq_iff (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation Q g m) (q q' : Q) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass D q = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass D q' ↔ ∃ c d : Q, IsUnit (m c) ∧ IsUnit (m d) ∧ q + c = q' + d := by
  rw [← D.associated_iff, Subtype.ext_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_val, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_val, Associates.mk_eq_mk_iff_associated]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_eq_one_iff (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation Q g m) (c : Q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass D c = 1 ↔ IsUnit (m c) := by
  rw [Subtype.ext_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_val, OneMemClass.coe_one, Associates.mk_eq_one]

end

section

variable {S S' : Type u} [CommRing S] [CommRing S'] {g : S} {g' : S'} {m : Q → S} {m' : Q → S'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_eq_of_eq (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation Q g m) (D' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation Q g' m') (hU : ∀ c : Q, IsUnit (m c) → IsUnit (m' c)) {q q' : Q}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass D q = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass D q') : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass D' q = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass D' q' := by
  obtain ⟨c, d, hc, hd, he⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_eq_iff D q q').1 h
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_eq_iff D' q q').2 ⟨c, d, hU c hc, hU d hd, he⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassMap (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation Q g m) (D' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation Q g' m') (z : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid g) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid g' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass D' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_surjective D z).choose

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassMap_divisorClass (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation Q g m) (D' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation Q g' m') (hU : ∀ c : Q, IsUnit (m c) → IsUnit (m' c)) (q : Q) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassMap D D' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass D q) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass D' q :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_eq_of_eq D D' hU (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_surjective D (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass D q)).choose_spec

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassHom (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation Q g m) (D' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation Q g' m') (hU : ∀ c : Q, IsUnit (m c) → IsUnit (m' c)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid g →* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid g' where
  toFun := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassMap D D'
  map_one' := by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_zero D, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassMap_divisorClass D D' hU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_zero]
  map_mul' z w := by
    obtain ⟨a, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_surjective D z
    obtain ⟨b, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_surjective D w
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassMap_divisorClass D D' hU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassMap_divisorClass D D' hU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassMap_divisorClass D D' hU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassHom_divisorClass (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation Q g m) (D' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation Q g' m') (hU : ∀ c : Q, IsUnit (m c) → IsUnit (m' c)) (q : Q) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassHom D D' hU (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass D q) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass D' q := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassMap_divisorClass D D' hU q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassHom_isFaceQuotient (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation Q g m) (D' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation Q g' m') (hU : ∀ c : Q, IsUnit (m c) → IsUnit (m' c)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsFaceQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassHom D D' hU) := by
  refine ⟨fun z => ?_, fun a b => ?_⟩
  · obtain ⟨q, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_surjective D' z
    exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass D q, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassHom_divisorClass D D' hU q⟩
  · obtain ⟨q, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_surjective D a
    obtain ⟨q', rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_surjective D b
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassHom_divisorClass, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassHom_divisorClass]
    constructor
    · intro h
      obtain ⟨c, d, hc, hd, he⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_eq_iff D' q q').1 h
      refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass D c, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass D d, ?_, ?_, ?_⟩
      · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassHom_divisorClass, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_eq_one_iff]; exact hc
      · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassHom_divisorClass, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_eq_one_iff]; exact hd
      · rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_add, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_add, he]
    · rintro ⟨c, d, hc, hd, he⟩
      have key := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassHom D D' hU) he
      rw [map_mul, map_mul, hc, hd, mul_one, mul_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassHom_divisorClass, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassHom_divisorClass] at key
      exact key

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.span_divisor_classes_eq_span {S : Type u} [CommRing S] (g : S) (T : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid g)) (B : Set S)
    (hB : ∀ b ∈ B, ∃ h : Associates.mk b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid g, (⟨Associates.mk b, h⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid g) ∈ T)
    (hT : ∀ t ∈ T, ∃ b ∈ B, ∃ h : Associates.mk b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid g, (⟨Associates.mk b, h⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid g) ∣ t) :
    Ideal.span {a | ∃ h : Associates.mk a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid g, (⟨Associates.mk a, h⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid g) ∈ T} = Ideal.span B := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro a ⟨h, ha⟩
    obtain ⟨b, hb, hbm, c, hc⟩ := hT _ ha
    have h2 : Associates.mk b ∣ Associates.mk a := ⟨c.1, congrArg Subtype.val hc⟩
    obtain ⟨d, rfl⟩ := Associates.mk_dvd_mk.mp h2
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span hb)
  · rw [Ideal.span_le]
    intro b hb
    exact Ideal.subset_span (hB b hb)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorClasses
