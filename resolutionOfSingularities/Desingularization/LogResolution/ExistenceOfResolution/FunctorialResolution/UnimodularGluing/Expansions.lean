import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.GordanLemma
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.Pairings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.UnimodularCones
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.Expansions
universe u

section

open Algebra

variable {M : Type u} [CommMonoid M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.pairing_prod (S : Finset (M →* Multiplicative ℕ)) (f : (M →* Multiplicative ℕ) → (M →* Multiplicative ℕ))
    (g : GrothendieckGroup M) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (∏ w ∈ S, f w) g = ∑ w ∈ S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (f w) g := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_one_left]
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul_left, ih]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.hom_ext_of_additive {f₁ f₂ : GrothendieckGroup M → ℤ} (h₁ : ∀ g h, f₁ (g * h) = f₁ g + f₁ h)
    (h₂ : ∀ g h, f₂ (g * h) = f₂ g + f₂ h) (h : ∀ m, f₁ (GrothendieckGroup.of m) = f₂ (GrothendieckGroup.of m))
    (g : GrothendieckGroup M) : f₁ g = f₂ g := by
  obtain ⟨a, b, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.exists_eq_of_div_of g
  have hd : ∀ f : GrothendieckGroup M → ℤ, (∀ g h, f (g * h) = f g + f h) →
      f (GrothendieckGroup.of a / GrothendieckGroup.of b) =
        f (GrothendieckGroup.of a) - f (GrothendieckGroup.of b) := by
    intro f hf
    have := hf (GrothendieckGroup.of a / GrothendieckGroup.of b) (GrothendieckGroup.of b)
    rw [div_mul_cancel] at this
    linarith
  rw [hd f₁ h₁, hd f₂ h₂, h a, h b]

set_option maxHeartbeats 1000000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.span_of_expansion (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M) {k : ℕ} (ρ : Fin k → (M →* Multiplicative ℕ))
    (hexp : ∀ u : M →* Multiplicative ℕ, ∃ a : Fin k → ℤ, ∀ g, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u g = ∑ j, a j * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (ρ j) g)
    (L : GrothendieckGroup M →* Multiplicative ℤ) :
    ∃ a : Fin k → ℤ, ∀ g, Multiplicative.toAdd (L g) = ∑ j, a j * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (ρ j) g := by
  classical
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.isCancelMul_of_torsionFree hM
  obtain ⟨t, ht⟩ := Monoid.isMulFG_iff.1 hM.2.2.1
  have hpos : ∀ m : M, ∃ w : M →* Multiplicative ℕ, m ≠ 1 → 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing w (GrothendieckGroup.of m) := by
    intro m
    by_cases hm : m = 1
    · exact ⟨1, fun h => absurd hm h⟩
    · by_contra hcon
      apply hm
      have h1 : GrothendieckGroup.of m = 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.eq_one_of_pairing_eq_zero hM (fun u => by
        have h2 : ¬ (0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (GrothendieckGroup.of m)) := fun h3 => hcon ⟨u, fun _ => h3⟩
        have h3 : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (GrothendieckGroup.of m) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_of]; positivity
        omega)
      exact GrothendieckGroup.of_injective (by rw [h1, map_one])
  choose w hw using hpos
  set us : M →* Multiplicative ℕ := ∏ m ∈ t.image w, m with hus
  have hus1 : ∀ m ∈ t, m ≠ 1 → 1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing us (GrothendieckGroup.of m) := by
    intro m hm hm1
    rw [hus, show (∏ m ∈ t.image w, m) = ∏ x ∈ t.image w, _root_.id x from rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.pairing_prod]
    have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (_root_.id (w m)) (GrothendieckGroup.of m) ≤
        ∑ x ∈ t.image w, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (_root_.id x) (GrothendieckGroup.of m) :=
      Finset.single_le_sum (f := fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (_root_.id x) (GrothendieckGroup.of m))
        (fun x _ => by simp only [_root_.id, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_of]; positivity) (Finset.mem_image_of_mem w hm)
    have := hw m hm1
    simp only [_root_.id] at hle ⊢
    omega
  set K : ℕ := ∑ m ∈ t, (Multiplicative.toAdd (L (GrothendieckGroup.of m))).natAbs
  set f : M → ℤ := fun m => Multiplicative.toAdd (L (GrothendieckGroup.of m)) +
    K * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing us (GrothendieckGroup.of m) with hf
  have fmul : ∀ a b, f (a * b) = f a + f b := by
    intro a b
    simp only [hf, map_mul, toAdd_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul]
    ring
  have fone : f 1 = 0 := by simp [hf, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_one]
  have fnn : ∀ m, 0 ≤ f m := by
    intro m
    have hm : m ∈ Submonoid.closure (↑t : Set M) := by rw [ht]; trivial
    induction hm using Submonoid.closure_induction with
    | mem x hx =>
      by_cases h1 : x = 1
      · rw [h1, fone]
      · have hK : (Multiplicative.toAdd (L (GrothendieckGroup.of x))).natAbs ≤ K :=
          Finset.single_le_sum (f := fun m => (Multiplicative.toAdd (L (GrothendieckGroup.of m))).natAbs)
            (fun _ _ => Nat.zero_le _) hx
        have h2 := hus1 x hx h1
        have h3 : -(Multiplicative.toAdd (L (GrothendieckGroup.of x))) ≤ (K : ℤ) := by
          have : -(Multiplicative.toAdd (L (GrothendieckGroup.of x))) ≤
              ((Multiplicative.toAdd (L (GrothendieckGroup.of x))).natAbs : ℤ) := by
            rw [Int.natCast_natAbs]
            exact neg_le_abs _
          exact le_trans this (by exact_mod_cast hK)
        simp only [hf]
        nlinarith
    | one => rw [fone]
    | mul x y _ _ hx hy => rw [fmul]; exact add_nonneg hx hy
  set u : M →* Multiplicative ℕ :=
    { toFun := fun m => Multiplicative.ofAdd (f m).toNat
      map_one' := by rw [fone]; rfl
      map_mul' := fun a b => by
        rw [fmul, Int.toNat_add (fnn a) (fnn b)]; rfl } with hu
  have hpu : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (GrothendieckGroup.of m) = f m := by
    intro m
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_of]
    show (((f m).toNat : ℕ) : ℤ) = f m
    exact Int.toNat_of_nonneg (fnn m)
  obtain ⟨a, ha⟩ := hexp u
  obtain ⟨b, hb⟩ := hexp us
  refine ⟨fun j => a j - K * b j, fun g => ?_⟩
  have key : Multiplicative.toAdd (L g) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u g - K * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing us g := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.hom_ext_of_additive (f₁ := fun g => Multiplicative.toAdd (L g)) (f₂ := fun g => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u g - K * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing us g)
    · intro g h
      show Multiplicative.toAdd (L (g * h)) = Multiplicative.toAdd (L g) + Multiplicative.toAdd (L h)
      rw [map_mul, toAdd_mul]
    · intro g h
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul]
      ring
    · intro m
      show Multiplicative.toAdd (L (GrothendieckGroup.of m)) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (GrothendieckGroup.of m) - K * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing us (GrothendieckGroup.of m)
      rw [hpu]
      simp only [hf]
      ring
  rw [key, ha g, hb g, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.Expansions
