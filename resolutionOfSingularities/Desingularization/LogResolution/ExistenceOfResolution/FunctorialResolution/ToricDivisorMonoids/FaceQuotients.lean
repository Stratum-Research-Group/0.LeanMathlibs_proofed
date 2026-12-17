import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.FaceQuotients
open AlgebraicGeometry

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.isToric_of_face_quotient {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))
    (hsat : ∀ a : Fin r → ℤ, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) (hQ : Q.FG)
    (F : Set (Fin r → ℤ)) (hF0 : (0 : Fin r → ℤ) ∈ F) (hFQ : F ⊆ Q)
    (hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F → a ∈ F)
    {P : Type u} [CommMonoid P] (φ : Multiplicative Q →* P) (hφ : Function.Surjective φ)
    (hker : ∀ a b : Multiplicative Q, φ a = φ b ↔
      ∃ c ∈ F, ∃ d ∈ F, ((Multiplicative.toAdd a : Q) : Fin r → ℤ) + c = (Multiplicative.toAdd b : Q) + d) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid P := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z h
    obtain ⟨a, rfl⟩ := hφ x
    obtain ⟨b, rfl⟩ := hφ y
    obtain ⟨c, rfl⟩ := hφ z
    rw [← map_mul, ← map_mul] at h
    obtain ⟨c1, hc1, d1, hd1, h⟩ := (hker _ _).1 h
    simp only [toAdd_mul, AddSubmonoid.coe_add] at h
    refine (hker a b).2 ⟨c1, hc1, d1, hd1, ?_⟩
    calc ((Multiplicative.toAdd a : Q) : Fin r → ℤ) + c1
        = ((Multiplicative.toAdd a : Q) : Fin r → ℤ) + (Multiplicative.toAdd c : Q) + c1
          - (Multiplicative.toAdd c : Q) := by abel
      _ = ((Multiplicative.toAdd b : Q) : Fin r → ℤ) + (Multiplicative.toAdd c : Q) + d1
          - (Multiplicative.toAdd c : Q) := by rw [h]
      _ = _ := by abel
  · intro x hx
    obtain ⟨a, rfl⟩ := hφ x
    obtain ⟨y, hy⟩ := hx.exists_right_inv
    obtain ⟨b, rfl⟩ := hφ y
    rw [← map_mul, ← map_one φ] at hy
    obtain ⟨c, hc, d, hd, h⟩ := (hker _ _).1 hy
    simp only [toAdd_mul, AddSubmonoid.coe_add, toAdd_one, ZeroMemClass.coe_zero, zero_add] at h
    have haF : ((Multiplicative.toAdd a : Q) : Fin r → ℤ) ∈ F := by
      refine hface _ (Multiplicative.toAdd a).2 (((Multiplicative.toAdd b : Q) : Fin r → ℤ) + c)
        (Q.add_mem (Multiplicative.toAdd b).2 (hFQ hc)) ?_
      rw [← add_assoc, h]; exact hd
    rw [← map_one φ]
    refine (hker _ _).2 ⟨0, hF0, _, haF, ?_⟩
    simp
  · have : Monoid.FG (Multiplicative Q) :=
      AddMonoid.fg_iff_mul_fg.1 ((AddMonoid.fg_iff_addSubmonoid_fg Q).2 hQ)
    exact Monoid.fg_of_surjective φ hφ
  · intro x y n hn hxy
    obtain ⟨a, rfl⟩ := hφ x
    obtain ⟨b, rfl⟩ := hφ y
    obtain ⟨z, hz⟩ := hxy
    obtain ⟨c, rfl⟩ := hφ z
    rw [← map_pow, ← map_pow, ← map_mul] at hz
    obtain ⟨c1, hc1, d1, hd1, h⟩ := (hker _ _).1 hz
    simp only [toAdd_mul, toAdd_pow, AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul] at h
    set A : Fin r → ℤ := ((Multiplicative.toAdd a : Q) : Fin r → ℤ)
    set B : Fin r → ℤ := ((Multiplicative.toAdd b : Q) : Fin r → ℤ)
    set C : Fin r → ℤ := ((Multiplicative.toAdd c : Q) : Fin r → ℤ)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have ht : B - A + c1 ∈ Q := by
      refine hsat _ (m + 1) (Nat.succ_pos m) ?_
      have e : (m + 1) • B = (m + 1) • A + C + d1 - c1 := eq_sub_of_add_eq h
      have : (m + 1) • (B - A + c1) = C + d1 + m • c1 := by
        rw [smul_add, smul_sub, e, succ_nsmul c1]; abel
      rw [this]
      exact Q.add_mem (Q.add_mem (Multiplicative.toAdd c).2 (hFQ hd1)) (Q.nsmul_mem (hFQ hc1) m)
    refine ⟨φ (Multiplicative.ofAdd (⟨B - A + c1, ht⟩ : Q)), ?_⟩
    rw [← map_mul]
    refine (hker _ _).2 ⟨c1, hc1, 0, hF0, ?_⟩
    simp only [toAdd_mul, toAdd_ofAdd, AddSubmonoid.coe_add, add_zero]
    abel

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.nonempty_mulEquiv_of_same_fibers {M P P' : Type*} [Monoid M] [Monoid P] [Monoid P'] (φ : M →* P) (φ' : M →* P')
    (hφ : Function.Surjective φ) (hφ' : Function.Surjective φ') (h : ∀ a b, φ a = φ b ↔ φ' a = φ' b) :
    Nonempty (P ≃* P') := by
  let s := Function.surjInv hφ
  have hs : ∀ p, φ (s p) = p := Function.surjInv_eq hφ
  let g : P →* P' :=
    { toFun := fun p => φ' (s p),
      map_one' := by
        show φ' (s 1) = 1
        rw [← map_one φ']
        exact (h _ _).1 (by rw [hs, map_one]),
      map_mul' := fun p q => by
        show φ' (s (p * q)) = φ' (s p) * φ' (s q)
        rw [← map_mul]
        exact (h _ _).1 (by rw [hs, map_mul, hs, hs]) }
  refine ⟨MulEquiv.ofBijective g ⟨?_, ?_⟩⟩
  · intro p q hpq
    have := (h _ _).2 hpq
    rwa [hs, hs] at this
  · intro p'
    obtain ⟨m, rfl⟩ := hφ' p'
    exact ⟨φ m, (h _ _).1 (hs _)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.isToric_of_forall_eq_one {P : Type u} [CommMonoid P] (h : ∀ a : P, a = 1) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid P := by
  have : Subsingleton P := ⟨fun a b => by rw [h a, h b]⟩
  refine ⟨fun a b _ _ => Subsingleton.elim a b, fun a _ => h a, Monoid.fg_of_finite, ?_⟩
  intro a b _ _ _
  exact ⟨1, Subsingleton.elim _ _⟩

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.mulEquivOfForallEqOne {P P' : Type*} [Monoid P] [Monoid P'] (h : ∀ a : P, a = 1) (h' : ∀ b : P', b = 1) :
    P ≃* P' where
  toFun _ := 1
  invFun _ := 1
  left_inv a := (h a).symm
  right_inv b := (h' b).symm
  map_mul' _ _ := (mul_one 1).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.powerDivisor_eq_one_of_isUnit {R : Type u} [CommRing R] {g : R} (hg : IsUnit g) (m : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid g) : m = 1 := by
  obtain ⟨n, hn⟩ := m.2
  have h1 : Associates.mk g = 1 := Associates.mk_eq_one.2 hg
  rw [h1, one_pow] at hn
  exact Subtype.ext ((Associates.isUnit_iff_eq_one _).1 (isUnit_of_dvd_one hn))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.finite_types_of_finset_reps (V : AlgebraicGeometry.Scheme.{u}) (f : Γ(V, ⊤))
    (hrep : ∃ s : Finset V, ∀ y : V, ∃ z ∈ s, Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f y ≃* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f z)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFinitelyManyTypes (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryType V f) := by
  obtain ⟨s, hs⟩ := hrep
  refine ⟨s.toList.map (fun z => CommMonCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f z)), ?_⟩
  intro M _ hM
  obtain ⟨_, y, ⟨ey⟩⟩ := hM
  obtain ⟨z, hz, ⟨ez⟩⟩ := hs y
  exact ⟨_, List.mem_map.2 ⟨z, Finset.mem_toList.2 hz, rfl⟩, ⟨ey.trans ez⟩⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.FaceQuotients
