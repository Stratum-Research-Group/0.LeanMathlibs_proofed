import Desingularization.LogResolution.AdditivePolynomials.MatrixLevelFiltration
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

variable {M : ℕ} {κ : Type u} [Field κ]

def levelSubgroup (Γ : Subgroup (GL (Fin M) κ)) (hΓ : ∀ g ∈ Γ, IsLowerUnitriangular (g : Matrix (Fin M) (Fin M) κ)) (r : ℕ) :
    Subgroup (GL (Fin M) κ) where
  carrier := {g | g ∈ Γ ∧ HasLevel r ((g : Matrix (Fin M) (Fin M) κ) - 1)}
  mul_mem' := by
    intro g h hg hh
    refine ⟨Γ.mul_mem hg.1 hh.1, ?_⟩
    have e : ((g * h : GL (Fin M) κ) : Matrix (Fin M) (Fin M) κ) - 1 =
        ((g : Matrix (Fin M) (Fin M) κ) - 1) * ((h : Matrix (Fin M) (Fin M) κ) - 1) +
          ((g : Matrix (Fin M) (Fin M) κ) - 1) + ((h : Matrix (Fin M) (Fin M) κ) - 1) := by
      rw [Units.val_mul]; noncomm_ring
    rw [e]
    exact (((hg.2.mul hh.2).mono (by omega)).add hg.2).add hh.2
  one_mem' := ⟨Γ.one_mem, by simpa using zero_hasLevel r⟩
  inv_mem' := by
    intro g hg
    refine ⟨Γ.inv_mem hg.1, ?_⟩
    have e : ((g⁻¹ : GL (Fin M) κ) : Matrix (Fin M) (Fin M) κ) - 1 =
        -(((g⁻¹ : GL (Fin M) κ) : Matrix (Fin M) (Fin M) κ) * ((g : Matrix (Fin M) (Fin M) κ) - 1)) := by
      rw [mul_sub, Units.inv_mul]; simp
    rw [e]
    simpa using ((hasLevel_zero_of_isLowerUnitriangular (hΓ _ (Γ.inv_mem hg.1))).mul hg.2).neg

variable (Γ : Subgroup (GL (Fin M) κ)) (hΓ : ∀ g ∈ Γ, IsLowerUnitriangular (g : Matrix (Fin M) (Fin M) κ))

lemma commutator_mem_levelSubgroup_succ {r : ℕ} (hr : 1 ≤ r) (x y : GL (Fin M) κ) (hx : x ∈ levelSubgroup Γ hΓ r)
    (hy : y ∈ levelSubgroup Γ hΓ r) : x * y * x⁻¹ * y⁻¹ ∈ levelSubgroup Γ hΓ (r + 1) := by
  refine ⟨Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hx.1 hy.1) (Γ.inv_mem hx.1)) (Γ.inv_mem hy.1), ?_⟩
  set X := (x : Matrix (Fin M) (Fin M) κ)
  set Y := (y : Matrix (Fin M) (Fin M) κ)
  set Xi := ((x⁻¹ : GL (Fin M) κ) : Matrix (Fin M) (Fin M) κ)
  set Yi := ((y⁻¹ : GL (Fin M) κ) : Matrix (Fin M) (Fin M) κ)
  have hX : X * Xi = 1 := Units.mul_inv x
  have hY : Y * Yi = 1 := Units.mul_inv y
  have e : ((x * y * x⁻¹ * y⁻¹ : GL (Fin M) κ) : Matrix (Fin M) (Fin M) κ) - 1 =
      ((X - 1) * (Y - 1) - (Y - 1) * (X - 1)) * (Xi * Yi) := by
    simp only [Units.val_mul]
    have : X * Y * Xi * Yi - 1 = (X * Y - Y * X) * (Xi * Yi) + (Y * (X * Xi) * Yi - 1) := by noncomm_ring
    rw [this, hX, mul_one, hY, sub_self, add_zero]; congr 1; noncomm_ring
  rw [e]
  have h1 : HasLevel (r + r) ((X - 1) * (Y - 1) - (Y - 1) * (X - 1)) := (hx.2.mul hy.2).sub (hy.2.mul hx.2)
  have h2 : HasLevel (0 + 0) (Xi * Yi) := (hasLevel_zero_of_isLowerUnitriangular (hΓ _ (Γ.inv_mem hx.1))).mul
    (hasLevel_zero_of_isLowerUnitriangular (hΓ _ (Γ.inv_mem hy.1)))
  exact (h1.mul h2).mono (by omega)

lemma pow_char_mem_levelSubgroup_succ (p : ℕ) [Fact p.Prime] [CharP κ p] {r : ℕ} (hr : 1 ≤ r) (x : GL (Fin M) κ)
    (hx : x ∈ levelSubgroup Γ hΓ r) : x ^ p ∈ levelSubgroup Γ hΓ (r + 1) := by
  refine ⟨Γ.pow_mem hx.1 p, ?_⟩
  rcases M with _ | M
  · intro a; exact a.elim0
  · have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have e : ((x ^ p : GL (Fin (M+1)) κ) : Matrix (Fin (M+1)) (Fin (M+1)) κ) - 1 =
        ((x : Matrix (Fin (M+1)) (Fin (M+1)) κ) - 1) ^ p := by
      rw [Units.val_pow_eq_pow_val]
      have := add_pow_char_of_commute (R := Matrix (Fin (M+1)) (Fin (M+1)) κ) p
        (Commute.one_right ((x : Matrix (Fin (M+1)) (Fin (M+1)) κ) - 1))
      rw [sub_add_cancel, one_pow] at this
      rw [this]; simp
    rw [e]
    exact (hx.2.pow p (by omega)).mono (by nlinarith)

lemma levelSubgroup_one : (levelSubgroup Γ hΓ 1 : Set (GL (Fin M) κ)) = Γ := by
  ext g; exact ⟨fun h => h.1, fun h => ⟨h, sub_one_hasLevel_one_of_isLowerUnitriangular (hΓ g h)⟩⟩

lemma levelSubgroup_succ_dim_finite : (levelSubgroup Γ hΓ (M + 1) : Set (GL (Fin M) κ)).Finite := by
  refine (Set.finite_singleton (1 : GL (Fin M) κ)).subset ?_
  intro g hg
  have := hg.2.eq_zero_of_le (by omega)
  exact Units.ext (sub_eq_zero.mp this)

include hΓ in
theorem exists_infinite_elementary_abelian_subset_generalLinearGroup (p : ℕ) [Fact p.Prime] [CharP κ p] (hinf : (Γ : Set (GL (Fin M) κ)).Infinite) :
    ∃ E : Set (GL (Fin M) κ), E ⊆ Γ ∧ E.Infinite ∧ (∀ x ∈ E, ∀ y ∈ E, x * y = y * x) ∧
      ∀ x ∈ E, x ^ p = 1 := by
  classical
  let P : ℕ → Prop := fun n => ¬ (levelSubgroup Γ hΓ (n + 1) : Set (GL (Fin M) κ)).Infinite
  have hex : ∃ n, P n := ⟨M, fun h => h (levelSubgroup_succ_dim_finite Γ hΓ)⟩
  set n₀ := Nat.find hex with hn₀
  have hspec : P n₀ := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos n₀ with h0 | hpos
  · exfalso; rw [h0] at hspec; apply hspec; simpa [levelSubgroup_one Γ hΓ] using hinf
  · obtain ⟨k, hk⟩ : ∃ k, n₀ = k + 1 := ⟨n₀ - 1, by omega⟩
    have hmin : ¬ P k := Nat.find_min hex (by omega)
    have hA : (levelSubgroup Γ hΓ (k + 1) : Set (GL (Fin M) κ)).Infinite := by simpa [P] using hmin
    have hF : (levelSubgroup Γ hΓ (k + 1 + 1) : Set (GL (Fin M) κ)).Finite := by
      have := hspec; rw [hk] at this; simpa [P] using this
    obtain ⟨E, hElementaryAbelian, hEinf, hEc, hEp⟩ := exists_infinite_elementary_abelian_of_finite_commutators p (levelSubgroup Γ hΓ (k + 1)) hA _ hF
      (fun x hx y hy => commutator_mem_levelSubgroup_succ Γ hΓ (by omega) x y hx hy)
      (fun x hx => pow_char_mem_levelSubgroup_succ Γ hΓ p (by omega) x hx)
    exact ⟨E, fun x hx => (hElementaryAbelian hx).1, hEinf, hEc, hEp⟩

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis
