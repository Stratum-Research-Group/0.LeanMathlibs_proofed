import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TriangularMatrix
universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.UnipotentGroups

open Submodule

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A] {n : ℕ} {b : Fin n → A}
  (hb : LinearIndependent κ b) (Γ : Subgroup (A ≃ₐ[κ] A))

def IsFlagCompatible (b : Fin n → A) (Γ : Subgroup (A ≃ₐ[κ] A)) : Prop :=
  ∀ g ∈ Γ, ∀ i, g (b i) - b i ∈ span κ (b '' {j | j < i})

def generalLinear (l : ℕ) : Set (A ≃ₐ[κ] A) := {g | g ∈ Γ ∧ lowerDiagonal (l + 1) (matrix hb g - 1)}

variable {hb Γ}

theorem generalLinear_zero (hΓ : IsFlagCompatible b Γ) {g : A ≃ₐ[κ] A} (hg : g ∈ Γ) : g ∈ generalLinear hb Γ 0 :=
  ⟨hg, matrix_lowerDegree hb g (hΓ g hg)⟩

theorem generalLinear_top (hgen : Algebra.adjoin κ (Set.range b) = ⊤) (hΓ : IsFlagCompatible b Γ) {g : A ≃ₐ[κ] A}
    {l : ℕ} (hl : n ≤ l + 1) (hg : g ∈ generalLinear hb Γ l) : g = 1 := by
  have h0 := eq_zero_of_lowerDegree (lowerDegree_mono hl hg.2)
  refine matrix_injective hb hgen (mem_span_of_lowerDegree hb g (hΓ g hg.1))
    (fun i => by rw [AlgEquiv.one_apply]; exact subset_span ⟨i, rfl⟩) ?_
  rw [matrix_one, ← sub_eq_zero, h0]

theorem generalLinear_commute (hΓ : IsFlagCompatible b Γ) {x c : A ≃ₐ[κ] A} {l : ℕ} (hx : x ∈ generalLinear hb Γ l) (hc : c ∈ Γ) :
    x * c * x⁻¹ * c⁻¹ ∈ generalLinear hb Γ (l + 1) := by
  set g := x * c * x⁻¹ * c⁻¹ with hgdef
  have hgΓ : g ∈ Γ := Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hx.1 hc) (Γ.inv_mem hx.1)) (Γ.inv_mem hc)
  refine ⟨hgΓ, ?_⟩
  have P : ∀ h ∈ Γ, ∀ i, h (b i) ∈ span κ (Set.range b) :=
    fun h hh => mem_span_of_lowerDegree hb h (hΓ h hh)
  have e1 : g * c * x = x * c := by rw [hgdef]; group
  have e2 : matrix hb (g * c * x) = matrix hb x * matrix hb c * matrix hb g := by
    rw [matrix_mul hb _ _ (P _ (Γ.mul_mem hgΓ hc)) (P _ hx.1), matrix_mul hb _ _ (P _ hgΓ) (P _ hc),
      mul_assoc]
  have e3 : matrix hb (x * c) = matrix hb c * matrix hb x := matrix_mul hb _ _ (P _ hx.1) (P _ hc)
  rw [e1, e3] at e2
  exact commute_lowerDegree (X := matrix hb x - 1) (Y := matrix hb c - 1) (E := matrix hb g - 1) hx.2
    (matrix_lowerDegree hb c (hΓ c hc)) (matrix_lowerDegree hb g (hΓ g hgΓ))
    (by simp only [add_sub_cancel]; exact e2.symm)

end

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A] {n : ℕ} {b : Fin n → A}
  {Γ : Subgroup (A ≃ₐ[κ] A)}

theorem commute_span {z : Matrix (Fin n) (Fin n) κ} {B : Set (Matrix (Fin n) (Fin n) κ)}
    (h : ∀ β ∈ B, z * β = β * z) {M : Matrix (Fin n) (Fin n) κ} (hM : M ∈ span κ B) :
    z * M = M * z := by
  induction hM using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
  | smul a x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul, hx]

theorem center_infinite (hb : LinearIndependent κ b) (hgen : Algebra.adjoin κ (Set.range b) = ⊤)
    (hΓ : IsFlagCompatible b Γ)
    (hinf : (Γ : Set (A ≃ₐ[κ] A)).Infinite) :
    {z | z ∈ Γ ∧ ∀ g ∈ Γ, g * z = z * g}.Infinite := by
  classical
  have P : ∀ h ∈ Γ, ∀ i, h (b i) ∈ span κ (Set.range b) :=
    fun h hh => mem_span_of_lowerDegree hb h (hΓ h hh)
  have hex : ∃ l, (generalLinear hb Γ (l + 1)).Finite := ⟨n, (Set.finite_singleton (1 : A ≃ₐ[κ] A)).subset
      fun g hg => generalLinear_top hgen hΓ (by omega) hg⟩
  have hfin : (generalLinear hb Γ (Nat.find hex + 1)).Finite := Nat.find_spec hex
  have hinfl : (generalLinear hb Γ (Nat.find hex)).Infinite := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]; exact hinf.mono fun g hg => generalLinear_zero hΓ hg
    · intro hf
      have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      apply this
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]
      exact hf
  set l := Nat.find hex
  obtain ⟨B, hBS, hBsp, hBli⟩ := exists_linearIndependent κ (matrix hb '' (Γ : Set (A ≃ₐ[κ] A)))
  have : Finite B := hBli.finite
  have hc : ∀ β : B, ∃ c ∈ Γ, matrix hb c = β := fun β => by
    obtain ⟨c, hc, e⟩ := hBS β.2
    exact ⟨c, hc, e⟩
  choose c hcΓ hcm using hc
  let f : (A ≃ₐ[κ] A) → (B → A ≃ₐ[κ] A) := fun x β => x * c β * x⁻¹ * (c β)⁻¹
  let T := Set.pi Set.univ (fun _ : B => generalLinear hb Γ (l + 1))
  have hT : T.Finite := Set.Finite.pi fun _ => hfin
  have hmaps : ∀ x ∈ generalLinear hb Γ l, f x ∈ T := fun x hx β _ => generalLinear_commute hΓ hx (hcΓ β)
  have hpig : ∃ y ∈ T, (generalLinear hb Γ l ∩ f ⁻¹' {y}).Infinite := by
    by_contra hcon
    push_neg at hcon
    apply hinfl
    refine (hT.biUnion fun y hy => hcon y hy).subset ?_
    intro x hx
    exact Set.mem_biUnion (hmaps x hx) ⟨hx, rfl⟩
  obtain ⟨y, -, hF⟩ := hpig
  obtain ⟨y₀, hy₀⟩ := hF.nonempty
  refine (hF.image (f := fun x => y₀⁻¹ * x) fun a _ b _ h => mul_left_cancel h).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  have hzΓ : y₀⁻¹ * x ∈ Γ := Γ.mul_mem (Γ.inv_mem hy₀.1.1) hx.1.1
  refine ⟨hzΓ, fun g hg => ?_⟩
  have hcomm : ∀ β, (y₀⁻¹ * x) * c β = c β * (y₀⁻¹ * x) := by
    intro β
    have h : x * c β * x⁻¹ * (c β)⁻¹ = y₀ * c β * y₀⁻¹ * (c β)⁻¹ :=
      congrFun ((Set.mem_singleton_iff.1 hx.2).trans (Set.mem_singleton_iff.1 hy₀.2).symm) β
    calc y₀⁻¹ * x * c β = y₀⁻¹ * (x * c β * x⁻¹ * (c β)⁻¹) * c β * x := by group
      _ = y₀⁻¹ * (y₀ * c β * y₀⁻¹ * (c β)⁻¹) * c β * x := by rw [h]
      _ = c β * (y₀⁻¹ * x) := by group
  set z := y₀⁻¹ * x
  have hmB : ∀ β ∈ B, matrix hb z * β = β * matrix hb z := by
    intro β hβ
    have e := congrArg (matrix hb) (hcomm ⟨β, hβ⟩)
    rw [matrix_mul hb _ _ (P _ hzΓ) (P _ (hcΓ _)), matrix_mul hb _ _ (P _ (hcΓ _)) (P _ hzΓ), hcm] at e
    exact e.symm
  have hg' : matrix hb g ∈ span κ B := by
    rw [hBsp]
    exact subset_span ⟨g, hg, rfl⟩
  refine matrix_injective hb hgen (P _ (Γ.mul_mem hg hzΓ)) (P _ (Γ.mul_mem hzΓ hg)) ?_
  rw [matrix_mul hb _ _ (P _ hg) (P _ hzΓ), matrix_mul hb _ _ (P _ hzΓ) (P _ hg)]
  exact commute_span hmB hg'

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.UnipotentGroups
