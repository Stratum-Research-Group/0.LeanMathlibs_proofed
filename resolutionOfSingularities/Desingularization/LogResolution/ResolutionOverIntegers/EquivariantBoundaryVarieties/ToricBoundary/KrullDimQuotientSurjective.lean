import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientByFace
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
universe u

theorem ringKrullDim_quotient_map_eq_of_surjective {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (hf : Function.Surjective f)
    (w : Ideal A) (hker : RingHom.ker f ≤ w) :
    ringKrullDim (B ⧸ w.map f) = ringKrullDim (A ⧸ w) := by
  have hs : Function.Surjective ((Ideal.Quotient.mk (w.map f)).comp f) :=
    Ideal.Quotient.mk_surjective.comp hf
  have hk : RingHom.ker ((Ideal.Quotient.mk (w.map f)).comp f) = w := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, Ideal.comap_map_of_surjective _ hf, ← RingHom.ker_eq_comap_bot,
      sup_eq_left.2 hker]
  exact ringKrullDim_eq_of_ringEquiv (((Ideal.quotEquivOfEq hk).symm.trans
    (RingHom.quotientKerEquivOfSurjective hs)).symm)

theorem height_span_singleton_eq_one_of_isMaximal {k : Type u} [CommRing k] [IsDomain k] [IsNoetherianRing k] {p : k} (hp : p ≠ 0)
    (hmax : (Ideal.span {p}).IsMaximal) : (Ideal.span {p}).height = 1 := by
  apply le_antisymm
  · refine (Ideal.height_le_spanFinrank _ hmax.ne_top).trans ?_
    have := Submodule.spanFinrank_span_le_ncard_of_finite (R := k) (Set.finite_singleton p)
    rw [Set.ncard_singleton] at this
    exact_mod_cast this
  · have : (Ideal.span {p}).IsPrime := hmax.isPrime
    rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot, Ideal.span_singleton_eq_bot]
    exact hp

theorem eq_sub_add_of_add_eq_of_add_eq (a b : ℕ∞) (D : WithBot ℕ∞) (n m : ℕ) (hmn : m ≤ n)
    (ha : (a : WithBot ℕ∞) + D = n) (hb : (b : WithBot ℕ∞) + D = m) :
    (a : WithBot ℕ∞) = ((n - m : ℕ) : WithBot ℕ∞) + b := by
  induction D using WithBot.recBotCoe with
  | bot => simp at ha
  | coe d =>
    have ha' : a + d = (n : ℕ∞) := by exact_mod_cast ha
    have hb' : b + d = (m : ℕ∞) := by exact_mod_cast hb
    have hd : d ≠ ⊤ := fun h => by simp [h] at hb'
    have haT : a ≠ ⊤ := fun h => by simp [h] at ha'
    have hbT : b ≠ ⊤ := fun h => by simp [h] at hb'
    lift a to ℕ using haT
    lift b to ℕ using hbT
    lift d to ℕ using hd
    have ha'' : a + d = n := by exact_mod_cast ha'
    have hb'' : b + d = m := by exact_mod_cast hb'
    have : a = n - m + b := by omega
    rw [this]
    norm_cast

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
