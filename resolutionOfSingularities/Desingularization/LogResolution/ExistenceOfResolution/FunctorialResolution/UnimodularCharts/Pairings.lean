import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBases
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.LinealitySet
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.Pairings
universe u

section

open Algebra

section
variable {M : Type u} [CommMonoid M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul (u : M →* Multiplicative ℕ) (g h : GrothendieckGroup M) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (g * h) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u g + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u h := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing, map_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_one (u : M →* Multiplicative ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (1 : GrothendieckGroup M) = 0 := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_inv (u : M →* Multiplicative ℕ) (g : GrothendieckGroup M) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u g⁻¹ = - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u g := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing, map_inv]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_div (u : M →* Multiplicative ℕ) (g h : GrothendieckGroup M) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (g / h) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u g - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u h := by
  rw [div_eq_mul_inv, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_inv]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_pow (u : M →* Multiplicative ℕ) (g : GrothendieckGroup M) (n : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (g ^ n) = n * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u g := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_zpow (u : M →* Multiplicative ℕ) (g : GrothendieckGroup M) (z : ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (g ^ z) = z * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u g := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing, map_zpow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_prod (u : M →* Multiplicative ℕ) {ι : Type*} (s : Finset ι) (f : ι → GrothendieckGroup M) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (∏ i ∈ s, f i) = ∑ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul, ih]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairingHom_of (u : M →* Multiplicative ℕ) (m : M) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairingHom u (GrothendieckGroup.of m) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.natToIntHom (u m) := by
  have := congrArg (fun F : M →* Multiplicative ℤ => F m) (GrothendieckGroup.lift.symm_apply_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.natToIntHom.comp u))
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_of (u : M →* Multiplicative ℕ) (m : M) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (GrothendieckGroup.of m) = ((Multiplicative.toAdd (u m) : ℕ) : ℤ) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairingHom_of]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.groupHom_ext {H : Type*} [CommGroup H] {f₁ f₂ : GrothendieckGroup M →* H}
    (h : ∀ m, f₁ (GrothendieckGroup.of m) = f₂ (GrothendieckGroup.of m)) : f₁ = f₂ := by
  apply GrothendieckGroup.lift.symm.injective
  exact MonoidHom.ext h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul_left (u u' : M →* Multiplicative ℕ) (g : GrothendieckGroup M) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (u * u') g = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u g + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u' g := by
  have : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairingHom (u * u') = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairingHom u * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairingHom u' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.groupHom_ext fun m => by
    rw [MonoidHom.mul_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairingHom_of, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairingHom_of, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairingHom_of, MonoidHom.mul_apply, map_mul]
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing, this]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_one_left (g : GrothendieckGroup M) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (1 : M →* Multiplicative ℕ) g = 0 := by
  have : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairingHom (1 : M →* Multiplicative ℕ) = 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.groupHom_ext fun m => by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairingHom_of, MonoidHom.one_apply, MonoidHom.one_apply, map_one]
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing, this]

end

section
variable {M : Type u} [CommMonoid M] {n : ℕ} {e : Fin n → GrothendieckGroup M} {r : Fin n → (M →* Multiplicative ℕ)}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis.pairing_prod_zpow (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis e r) (j : Fin n) (c : Fin n → ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (r j) (∏ i, e i ^ c i) = c j := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_prod]; simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_zpow, h.2]; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis.expand (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis e r) (g : GrothendieckGroup M) : g = ∏ i, e i ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (r i) g := by
  obtain ⟨c, rfl⟩ := h.1 g
  congr 1; funext i; rw [h.pairing_prod_zpow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis.pairing_eq_sum (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis e r) (u : M →* Multiplicative ℕ) (g : GrothendieckGroup M) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u g = ∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (r i) g * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (e i) := by
  conv_lhs => rw [h.expand g]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_prod]; simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_zpow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis.inj (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis e r) {g g' : GrothendieckGroup M} (hh : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (r i) g = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (r i) g') : g = g' := by
  rw [h.expand g, h.expand g']; simp only [hh]

end

section
variable {M : Type u} [CommMonoid M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.exists_monoidHom_pairing_eq (L : GrothendieckGroup M →* Multiplicative ℤ)
    (hL : ∀ m, 0 ≤ Multiplicative.toAdd (L (GrothendieckGroup.of m))) :
    ∃ u : M →* Multiplicative ℕ, ∀ g, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u g = Multiplicative.toAdd (L g) := by
  let u : M →* Multiplicative ℕ :=
    { toFun := fun m => Multiplicative.ofAdd (Multiplicative.toAdd (L (GrothendieckGroup.of m))).toNat
      map_one' := by simp
      map_mul' := fun a b => by
        rw [map_mul, map_mul, toAdd_mul, Int.toNat_add (hL a) (hL b)]; rfl }
  have hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairingHom u = L := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.groupHom_ext fun m => by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairingHom_of]
    show Multiplicative.ofAdd (((Multiplicative.toAdd (L (GrothendieckGroup.of m))).toNat : ℕ) : ℤ) = _
    rw [Int.toNat_of_nonneg (hL m)]; rfl
  exact ⟨u, fun g => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing, hu]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.gordan_lemma {n : ℕ} {e : Fin n → GrothendieckGroup M} {r : Fin n → (M →* Multiplicative ℕ)} (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis e r)
    (S : Finset (GrothendieckGroup M)) (hS : ∀ m, GrothendieckGroup.of m ∈ Submonoid.closure (S : Set (GrothendieckGroup M)))
    (x : GrothendieckGroup M) (hx : ∀ u : M →* Multiplicative ℕ, (∀ s ∈ S, 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u s) → 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u x) :
    ∃ N : ℕ, 0 < N ∧ x ^ N ∈ Submonoid.closure (S : Set (GrothendieckGroup M)) := by
  classical
  let crd : GrothendieckGroup M → (Fin n → ℤ) := fun y i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (r i) y
  have crd_mul : ∀ a b, crd (a * b) = crd a + crd b := fun a b => by funext i; simp [crd, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul]
  have crd_one : crd 1 = 0 := by funext i; simp [crd, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_one]
  let g : Fin S.card → Fin n → ℤ := fun j => crd (S.equivFin.symm j)
  have h1 : ∀ y ∈ Submonoid.closure (S : Set (GrothendieckGroup M)), crd y ∈ AddSubmonoid.closure (Set.range g) := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem y hy =>
      apply AddSubmonoid.subset_closure
      exact ⟨S.equivFin ⟨y, hy⟩, by simp [g]⟩
    | one => rw [crd_one]; exact zero_mem _
    | mul a b _ _ ha hb => rw [crd_mul]; exact add_mem ha hb
  have h2 : ∀ z ∈ AddSubmonoid.closure (Set.range g), ∃ y ∈ Submonoid.closure (S : Set (GrothendieckGroup M)), crd y = z := by
    intro z hz
    induction hz using AddSubmonoid.closure_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact ⟨_, Submonoid.subset_closure (S.equivFin.symm j).2, rfl⟩
    | zero => exact ⟨1, one_mem _, crd_one⟩
    | add a b _ _ ha hb =>
      obtain ⟨y, hy, rfl⟩ := ha
      obtain ⟨y', hy', rfl⟩ := hb
      exact ⟨y * y', mul_mem hy hy', crd_mul _ _⟩
  obtain ⟨N, hN, hmem⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.ConeDuality.exists_nsmul_mem_closure_of_dual_nonneg g (crd x) (by
    intro lam hlam _ _
    let L : GrothendieckGroup M →* Multiplicative ℤ :=
      { toFun := fun y => Multiplicative.ofAdd (lam (crd y))
        map_one' := by rw [crd_one, map_zero]; rfl
        map_mul' := fun a b => by rw [crd_mul, map_add]; rfl }
    obtain ⟨u, hu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.exists_monoidHom_pairing_eq L (fun m => hlam _ (h1 _ (hS m)))
    have := hx u (fun s hs => by
      rw [hu]; exact hlam _ (h1 _ (Submonoid.subset_closure hs)))
    rw [hu] at this; exact this)
  obtain ⟨y, hy, hyx⟩ := h2 _ hmem
  refine ⟨N, hN, ?_⟩
  have : y = x ^ N := hU.inj fun i => by
    have := congrFun hyx i
    simp only [crd, Pi.smul_apply] at this
    rw [this, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_pow, nsmul_eq_mul]
  rw [← this]; exact hy

end

section
variable {M : Type u} [CommMonoid M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.exists_eq_of_div_of (x : GrothendieckGroup M) :
    ∃ a b : M, x = GrothendieckGroup.of a / GrothendieckGroup.of b := by
  induction x using Localization.induction_on with
  | H y =>
    obtain ⟨a, ⟨b, hb⟩⟩ := y
    refine ⟨a, b, ?_⟩
    have e1 : ∀ c : M, GrothendieckGroup.of c = Localization.mk c (1 : (⊤ : Submonoid M)) :=
      fun c => (Localization.mk_one_eq_monoidOf_mk c).symm
    rw [e1, e1, GrothendieckGroup.mk_div_mk]
    congr 1 <;> simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.isCancelMul_of_torsionFree (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M) : IsCancelMul M := by
  have : IsRightCancelMul M := ⟨fun a b c h => hM.1 b c a h⟩
  exact CommMagma.IsRightCancelMul.toIsCancelMul M

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.mem_range_of_pow_mem_range (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M) {x : GrothendieckGroup M} {N : ℕ} (hN : 0 < N)
    (h : x ^ N ∈ Set.range (GrothendieckGroup.of (M := M))) : x ∈ Set.range (GrothendieckGroup.of (M := M)) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.isCancelMul_of_torsionFree hM
  obtain ⟨a, b, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.exists_eq_of_div_of x
  obtain ⟨c, hc⟩ := h
  have key : a ^ N = c * b ^ N := by
    apply GrothendieckGroup.of_injective
    rw [map_pow, map_mul, map_pow, hc, div_pow, div_mul_cancel]
  obtain ⟨p, rfl⟩ := hM.2.2.2 b a N hN ⟨c, by rw [key, mul_comm]⟩
  exact ⟨p, by rw [map_mul, mul_div_cancel_left]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.mem_range_of_pairing_nonneg (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M) {n : ℕ} {e : Fin n → GrothendieckGroup M}
    {r : Fin n → (M →* Multiplicative ℕ)} (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis e r) {x : GrothendieckGroup M} (hx : ∀ u, 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u x) :
    x ∈ Set.range (GrothendieckGroup.of (M := M)) := by
  classical
  obtain ⟨t, ht⟩ := Monoid.isMulFG_iff.1 hM.2.2.1
  have hS : ∀ m, GrothendieckGroup.of m ∈
      Submonoid.closure ((t.image GrothendieckGroup.of : Finset _) : Set (GrothendieckGroup M)) := by
    intro m
    have hm : m ∈ Submonoid.closure (t : Set M) := by rw [ht]; trivial
    rw [Finset.coe_image, ← MonoidHom.map_mclosure]
    exact Submonoid.mem_map_of_mem _ hm
  obtain ⟨N, hN, hxN⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.gordan_lemma hU _ hS x (fun u _ => hx u)
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.mem_range_of_pow_mem_range hM hN
  have hle : Submonoid.closure ((t.image GrothendieckGroup.of : Finset _) : Set (GrothendieckGroup M)) ≤
      MonoidHom.mrange (GrothendieckGroup.of (M := M)) := by
    rw [Submonoid.closure_le, Finset.coe_image]
    rintro _ ⟨m, _, rfl⟩; exact ⟨m, rfl⟩
  obtain ⟨m, hm⟩ := hle hxN
  exact ⟨m, hm⟩

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.Pairings
