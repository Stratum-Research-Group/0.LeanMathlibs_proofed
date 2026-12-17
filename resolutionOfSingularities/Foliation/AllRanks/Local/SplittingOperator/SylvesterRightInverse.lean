import Foliation.AllRanks.Local.SplittingOperator.MaxNormRiccati

universe u

namespace Foliation.AllRanks.Local.SplittingOperator

open Curves.Local.Derivations Statement

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section
variable {d₁ d₂ : Type} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]

theorem exists_sylvesterRightInv_coeffs (κ : IntermediateField k Ω) (a₁ : Matrix d₁ d₁ Ω) (a₂ : Matrix d₂ d₂ Ω)
    (h₁ : ∀ i j, a₁ i j ∈ κ) (h₂ : ∀ i j, a₂ i j ∈ κ)
    (hinj : ∀ C : Matrix d₂ d₁ Ω, C * a₁ - a₂ * C = 0 → C = 0) :
    ∃ G : d₂ → d₁ → Matrix d₂ d₁ Ω, (∀ i j a b, G i j a b ∈ κ) ∧
      ∀ i j, G i j * a₁ - a₂ * G i j = Matrix.single i j 1 := by
  let b₁ : Matrix d₁ d₁ κ := Matrix.of fun i j => ⟨a₁ i j, h₁ i j⟩
  let b₂ : Matrix d₂ d₂ κ := Matrix.of fun i j => ⟨a₂ i j, h₂ i j⟩
  have hb₁ : ∀ i j, ((b₁ i j : κ) : Ω) = a₁ i j := fun _ _ => rfl
  have hb₂ : ∀ i j, ((b₂ i j : κ) : Ω) = a₂ i j := fun _ _ => rfl
  let f : Matrix d₂ d₁ κ →ₗ[κ] Matrix d₂ d₁ κ :=
    { toFun := fun C => C * b₁ - b₂ * C
      map_add' := fun X Y => by simp only [Matrix.add_mul, Matrix.mul_add]; abel
      map_smul' := fun c X => by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, RingHom.id_apply] }
  have hmap : ∀ C : Matrix d₂ d₁ κ, (f C).map (fun x => (x : Ω)) =
      C.map (fun x => (x : Ω)) * a₁ - a₂ * C.map (fun x => (x : Ω)) := by
    intro C
    ext i j
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Matrix.map_apply, Matrix.sub_apply,
      Matrix.mul_apply]
    push_cast
    simp only [hb₁, hb₂]
  have hinjf : Function.Injective f := by
    intro X Y hXY
    have h0 : f (X - Y) = 0 := by rw [map_sub, hXY, sub_self]
    have h1 := hinj ((X - Y).map fun x => (x : Ω)) (by rw [← hmap, h0]; ext; simp)
    ext i j
    have := congrFun (congrFun h1 i) j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.zero_apply] at this
    exact sub_eq_zero.1 this
  have hsurj := LinearMap.injective_iff_surjective.1 hinjf
  choose P hP using fun (p : d₂ × d₁) => hsurj (Matrix.single p.1 p.2 1)
  refine ⟨fun i j => (P (i, j)).map fun x => (x : Ω), fun i j a b => (P (i, j) a b).2, fun i j => ?_⟩
  rw [← hmap, hP (i, j)]
  ext a b
  simp only [Matrix.map_apply, Matrix.single_apply]
  split_ifs <;> simp

def sylvesterRightInv (G : d₂ → d₁ → Matrix d₂ d₁ Ω) (X : Matrix d₂ d₁ Ω) : Matrix d₂ d₁ Ω :=
  ∑ i, ∑ j, X i j • G i j

theorem sylvesterRightInv_spec {a₁ : Matrix d₁ d₁ Ω} {a₂ : Matrix d₂ d₂ Ω} {G : d₂ → d₁ → Matrix d₂ d₁ Ω}
    (hG : ∀ i j, G i j * a₁ - a₂ * G i j = Matrix.single i j 1) (X : Matrix d₂ d₁ Ω) :
    sylvesterRightInv G X * a₁ - a₂ * sylvesterRightInv G X = X := by
  have e : sylvesterRightInv G X * a₁ - a₂ * sylvesterRightInv G X = ∑ i, ∑ j, X i j • (G i j * a₁ - a₂ * G i j) := by
    unfold sylvesterRightInv
    rw [Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  rw [e]
  simp only [hG, Matrix.smul_single, smul_eq_mul, mul_one]
  exact (Matrix.matrix_eq_sum_single X).symm

theorem sylvesterRightInv_add (G : d₂ → d₁ → Matrix d₂ d₁ Ω) (X Y : Matrix d₂ d₁ Ω) :
    sylvesterRightInv G (X + Y) = sylvesterRightInv G X + sylvesterRightInv G Y := by
  unfold sylvesterRightInv
  simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem sylvesterRightInv_neg (G : d₂ → d₁ → Matrix d₂ d₁ Ω) (X : Matrix d₂ d₁ Ω) :
    sylvesterRightInv G (-X) = -sylvesterRightInv G X := by
  unfold sylvesterRightInv
  simp only [Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem sylvesterRightInv_mem (G : d₂ → d₁ → Matrix d₂ d₁ Ω) (P : Ω → Prop) (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hmul : ∀ x i j a b, P x → P (x * G i j a b))
    (X : Matrix d₂ d₁ Ω) (hX : ∀ i j, P (X i j)) : ∀ a b, P (sylvesterRightInv G X a b) := by
  intro a b
  unfold sylvesterRightInv
  rw [Matrix.sum_apply]
  refine Finset.sum_induction _ P hadd h0 fun i _ => ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_induction _ P hadd h0 fun j _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact hmul _ i j a b (hX i j)

end

end Foliation.AllRanks.Local.SplittingOperator
