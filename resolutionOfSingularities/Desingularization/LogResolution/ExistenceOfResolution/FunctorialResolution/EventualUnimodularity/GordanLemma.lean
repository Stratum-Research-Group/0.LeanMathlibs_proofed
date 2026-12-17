import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.PositiveSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.Pairings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBases
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.LinealitySet
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.GordanLemma
universe u

section

open Algebra

variable {M : Type u} [CommMonoid M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.eq_one_of_pow_eq_one (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M) {g : GrothendieckGroup M} {n : ℕ} (hn : 0 < n) (h : g ^ n = 1) : g = 1 := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.isCancelMul_of_torsionFree hM
  obtain ⟨a, ha⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.mem_range_of_pow_mem_range hM hn (x := g) ⟨1, by rw [h, map_one]⟩
  obtain ⟨b, hb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.mem_range_of_pow_mem_range hM hn (x := g⁻¹) ⟨1, by rw [inv_pow, h, inv_one, map_one]⟩
  have hab : a * b = 1 := GrothendieckGroup.of_injective (by rw [map_mul, ha, hb, mul_inv_cancel, map_one])
  have h1 : a = 1 := hM.2.1 a (IsUnit.of_mul_eq_one b hab)
  rw [← ha, h1, map_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.grothendieckGroup_fg (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M) : Group.FG (GrothendieckGroup M) := by
  classical
  obtain ⟨t, ht⟩ := Monoid.isMulFG_iff.1 hM.2.2.1
  refine Group.isMulFG_iff.2 ⟨t.image GrothendieckGroup.of, ?_⟩
  rw [_root_.eq_top_iff]; intro g _
  obtain ⟨a, b, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.exists_eq_of_div_of g
  have hm : ∀ m : M, GrothendieckGroup.of m ∈
      Subgroup.closure ((t.image GrothendieckGroup.of : Finset _) : Set (GrothendieckGroup M)) := by
    intro m
    have hm : m ∈ Submonoid.closure (t : Set M) := by rw [ht]; trivial
    have h2 : GrothendieckGroup.of m ∈
        Submonoid.closure ((t.image GrothendieckGroup.of : Finset _) : Set (GrothendieckGroup M)) := by
      rw [Finset.coe_image, ← MonoidHom.map_mclosure]; exact Submonoid.mem_map_of_mem _ hm
    exact (Submonoid.closure_le (S := (Subgroup.closure
      ((t.image GrothendieckGroup.of : Finset _) : Set (GrothendieckGroup M))).toSubmonoid)).2
      Subgroup.subset_closure h2
  exact div_mem (hm a) (hm b)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.exists_injective_hom_to_lattice (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M) :
    ∃ (k : ℕ) (C : GrothendieckGroup M →* Multiplicative (Fin k → ℤ)), Function.Injective C := by
  haveI : Group.FG (GrothendieckGroup M) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.grothendieckGroup_fg hM
  haveI : Module.Finite ℤ (Additive (GrothendieckGroup M)) := Module.Finite.iff_addGroup_fg.2 inferInstance
  haveI : Module.IsTorsionFree ℤ (Additive (GrothendieckGroup M)) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r m h
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      have h1 : (Additive.toMul m) ^ r = 1 := by
        have := congrArg Additive.toMul h; simpa using this
      have h2 : (Additive.toMul m) ^ r.natAbs = 1 := by
        rcases Int.natAbs_eq r with e | e
        · rw [e] at h1; simpa using h1
        · rw [e] at h1; simpa using h1
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.eq_one_of_pow_eq_one hM (Int.natAbs_pos.2 hr) h2
      have e2 : m = Additive.ofMul (Additive.toMul m) := rfl
      rw [e2, this]; rfl
  obtain ⟨k, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Additive (GrothendieckGroup M))
  refine ⟨k, MonoidHom.mk' (fun y => Multiplicative.ofAdd (fun i => b.repr (Additive.ofMul y) i)) (fun x y => by
    apply Multiplicative.toAdd.injective; funext i
    show b.repr (Additive.ofMul (x * y)) i = b.repr (Additive.ofMul x) i + b.repr (Additive.ofMul y) i
    rw [ofMul_mul, map_add]; rfl), ?_⟩
  intro x y hxy
  have h1 : b.repr (Additive.ofMul x) = b.repr (Additive.ofMul y) := by
    ext i
    exact congrFun (congrArg Multiplicative.toAdd hxy) i
  exact Additive.ofMul.injective (b.repr.injective h1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.gordan_lemma_of_embedding {k : ℕ} (C : GrothendieckGroup M →* Multiplicative (Fin k → ℤ)) (hC : Function.Injective C)
    (S : Finset (GrothendieckGroup M)) (hS : ∀ m, GrothendieckGroup.of m ∈ Submonoid.closure (S : Set (GrothendieckGroup M)))
    (x : GrothendieckGroup M) (hx : ∀ u : M →* Multiplicative ℕ, (∀ s ∈ S, 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u s) → 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u x) :
    ∃ N : ℕ, 0 < N ∧ x ^ N ∈ Submonoid.closure (S : Set (GrothendieckGroup M)) := by
  classical
  let crd : GrothendieckGroup M → (Fin k → ℤ) := fun y => Multiplicative.toAdd (C y)
  have crd_mul : ∀ a b, crd (a * b) = crd a + crd b := fun a b => by simp [crd, map_mul]
  have crd_one : crd 1 = 0 := by simp [crd]
  let g : Fin S.card → Fin k → ℤ := fun j => crd (S.equivFin.symm j)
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
  have : y = x ^ N := hC (by
    apply Multiplicative.toAdd.injective
    rw [map_pow, toAdd_pow]; exact hyx)
  rw [← this]; exact hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.mem_range_of_pairing_nonneg (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M) {x : GrothendieckGroup M} (hx : ∀ u, 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u x) :
    x ∈ Set.range (GrothendieckGroup.of (M := M)) := by
  classical
  obtain ⟨k, C, hC⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.exists_injective_hom_to_lattice hM
  obtain ⟨t, ht⟩ := Monoid.isMulFG_iff.1 hM.2.2.1
  have hS : ∀ m, GrothendieckGroup.of m ∈
      Submonoid.closure ((t.image GrothendieckGroup.of : Finset _) : Set (GrothendieckGroup M)) := by
    intro m
    have hm : m ∈ Submonoid.closure (t : Set M) := by rw [ht]; trivial
    rw [Finset.coe_image, ← MonoidHom.map_mclosure]
    exact Submonoid.mem_map_of_mem _ hm
  obtain ⟨N, hN, hxN⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.gordan_lemma_of_embedding C hC _ hS x (fun u _ => hx u)
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.mem_range_of_pow_mem_range hM hN
  have hle : Submonoid.closure ((t.image GrothendieckGroup.of : Finset _) : Set (GrothendieckGroup M)) ≤
      MonoidHom.mrange (GrothendieckGroup.of (M := M)) := by
    rw [Submonoid.closure_le, Finset.coe_image]
    rintro _ ⟨m, _, rfl⟩; exact ⟨m, rfl⟩
  obtain ⟨m, hm⟩ := hle hxN
  exact ⟨m, hm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.eq_one_of_pairing_eq_zero (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M) {g : GrothendieckGroup M} (hg : ∀ u : M →* Multiplicative ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u g = 0) : g = 1 := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.isCancelMul_of_torsionFree hM
  obtain ⟨a, ha⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.mem_range_of_pairing_nonneg hM (x := g) (fun u => by rw [hg u])
  obtain ⟨b, hb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.mem_range_of_pairing_nonneg hM (x := g⁻¹) (fun u => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_inv, hg u]; simp)
  have hab : a * b = 1 := GrothendieckGroup.of_injective (by rw [map_mul, ha, hb, mul_inv_cancel, map_one])
  have h1 : a = 1 := hM.2.1 a (IsUnit.of_mul_eq_one b hab)
  rw [← ha, h1, map_one]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.GordanLemma
