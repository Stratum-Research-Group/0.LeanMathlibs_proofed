import Foliation.Curves.GlobalStep.DerivationValuationBound
import Foliation.Statement.LogCanonicalModelProjective

namespace Foliation.Curves.GlobalStep
open MvPolynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem withTopInt_le_sub_one_iff (a : ℤ) (w : WithTop ℤ) :
    (a : WithTop ℤ) ≤ w - 1 ↔ ((a + 1 : ℤ) : WithTop ℤ) ≤ w := by
  induction w using WithTop.recTopCoe with
  | top => simp
  | coe w => norm_cast; omega

theorem withTopInt_sub_one_eq_iff (a : ℤ) (w : WithTop ℤ) :
    w - 1 = (a : WithTop ℤ) ↔ w = ((a + 1 : ℤ) : WithTop ℤ) := by
  induction w using WithTop.recTopCoe with
  | top =>
    simp
    intro h
    exact WithTop.coe_ne_top (show ((a + 1 : ℤ) : WithTop ℤ) = ⊤ by rw [h]; norm_cast)
  | coe w => norm_cast; omega

theorem withTopInt_sub_one_eq_top_iff (w : WithTop ℤ) : w - 1 = ⊤ ↔ w = ⊤ := by
  induction w using WithTop.recTopCoe with
  | top => simp
  | coe w => norm_cast; simp

namespace DivisorialValuationCoordinates

variable (D : DivisorialValuationCoordinates k K)

theorem val_intCast_nonneg (b : ℤ) : 0 ≤ D.μ (b : K) := by
  rw [show (b : K) = algebraMap k K (b : k) by simp]
  by_cases h : (b : k) = 0
  · rw [h, map_zero, AddValuation.map_zero]; exact le_top
  · rw [D.val_algebraMap_eq_zero _ h]

theorem derivation_eq_zero_on_coordinateField (θ : Derivation k K K) (h1 : θ D.s = 0) (h2 : ∀ j, θ (D.y j) = 0)
    (f : K) (hf : f ∈ D.coordinateField) : θ f = 0 := by
  have hz : ∀ i, θ (D.coordinates i) = 0 := fun i => Fin.cases h1 h2 i
  have hP : ∀ P : MvPolynomial (Fin (D.n + 1)) k, θ (aeval D.coordinates P) = 0 := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => rw [aeval_C, θ.map_algebraMap]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp => rw [map_mul, aeval_X, θ.leibniz, hp, hz i, smul_zero, smul_zero, add_zero]
  obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hf
  rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨T, rfl⟩ := ht
  change θ (aeval D.coordinates P / aeval D.coordinates T) = 0
  rw [θ.leibniz_div, hP, hP, smul_zero, smul_zero, sub_zero, smul_zero]

variable [CharZero k] [FiniteDimensional D.coordinateField K]

theorem derivation_eq_zero_of_coordinates (θ : Derivation k K K) (h1 : θ D.s = 0) (h2 : ∀ j, θ (D.y j) = 0) : θ = 0 := by
  have hF := D.derivation_eq_zero_on_coordinateField θ h1 h2
  let θ' : Derivation D.coordinateField K K :=
    { toFun := θ
      map_add' := θ.map_add
      map_smul' := fun f x => by
        show θ (algebraMap D.coordinateField K f * x) = f • θ x
        rw [θ.leibniz, hF (algebraMap D.coordinateField K f) f.2, smul_zero, add_zero, smul_eq_mul,
          Algebra.smul_def]
      map_one_eq_zero' := θ.map_one_eq_zero
      leibniz' := θ.leibniz }
  ext x
  have hsep : (minpoly D.coordinateField x).Separable := Algebra.IsSeparable.isSeparable D.coordinateField x
  have h0 := θ'.map_aeval (minpoly D.coordinateField x) x
  rw [minpoly.aeval, map_zero] at h0
  have hd := hsep.aeval_derivative_ne_zero (minpoly.aeval D.coordinateField x)
  have : θ' x = 0 := (smul_eq_zero.mp h0.symm).resolve_left hd
  exact this

theorem val_derivation_ge_add_of_coordinates (θ : Derivation k K K) (a : ℤ) (h1 : ((a + 1 : ℤ) : WithTop ℤ) ≤ D.μ (θ D.s))
    (h2 : ∀ j, (a : WithTop ℤ) ≤ D.μ (θ (D.y j))) (f : K) (hf : f ≠ 0) :
    D.μ f + a ≤ D.μ (θ f) := by
  obtain ⟨b, hb⟩ := val_exists_intCast_of_ne_zero D.μ f hf
  have hs0 := D.s_ne_zero
  set u := f / D.s ^ b with hu
  have hfu : f = D.s ^ b * u := by rw [hu, mul_div_cancel₀ _ (zpow_ne_zero b hs0)]
  have hμu : 0 ≤ D.μ u := by
    rw [hu, D.μ.map_div, hb, val_zpow_of_val_eq_one D.μ D.s D.val_s_eq_one]; simp
  have ha1 : (a : WithTop ℤ) ≤ D.μ (θ D.s) :=
    le_trans (by exact_mod_cast (by omega : a ≤ a + 1)) h1
  have hθu : (a : WithTop ℤ) ≤ D.μ (θ u) := D.val_derivation_ge_of_coordinates θ a ha1 h2 u hμu
  rw [hb, hfu, θ.leibniz, θ.leibniz_zpow]
  refine le_trans (le_min ?_ ?_) (D.μ.map_add _ _)
  · rw [smul_eq_mul, D.μ.map_mul, val_zpow_of_val_eq_one D.μ D.s D.val_s_eq_one]
    exact add_le_add_right hθu _
  · rw [smul_eq_mul, D.μ.map_mul, zsmul_eq_mul, D.μ.map_mul, smul_eq_mul, D.μ.map_mul,
      val_zpow_of_val_eq_one D.μ D.s D.val_s_eq_one]
    calc ((b : ℤ) : WithTop ℤ) + (a : WithTop ℤ)
        = 0 + (0 + (((b - 1 : ℤ) : WithTop ℤ) + ((a + 1 : ℤ) : WithTop ℤ))) := by
          rw [zero_add, zero_add, ← WithTop.coe_add, ← WithTop.coe_add]; congr 1; ring
      _ ≤ _ := add_le_add hμu (add_le_add (D.val_intCast_nonneg b) (add_le_add_right h1 _))

theorem exists_orderOfDerivationEq_of_derivation_ne_zero (θ : Derivation k K K) (hθ : θ ≠ 0) :
    ∃ a : ℤ, (((a + 1 : ℤ) : WithTop ℤ) ≤ D.μ (θ D.s) ∧ ∀ j, (a : WithTop ℤ) ≤ D.μ (θ (D.y j))) ∧
      (D.μ (θ D.s) = ((a + 1 : ℤ) : WithTop ℤ) ∨ ∃ j, D.μ (θ (D.y j)) = (a : WithTop ℤ)) ∧
      Statement.ProjectiveCoordinates.OrderOfDerivationEq D.μ (⇑θ) 1 (a : WithTop ℤ) := by
  let g : Fin (D.n + 1) → WithTop ℤ :=
    fun i => Fin.cases (D.μ (θ D.s) - 1) (fun j => D.μ (θ (D.y j))) i
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  have hne : g i0 ≠ ⊤ := by
    intro htop
    apply hθ
    apply D.derivation_eq_zero_of_coordinates θ
    · have := hi0 0 (Finset.mem_univ _)
      rw [htop, top_le_iff] at this
      exact (AddValuation.top_iff _).mp ((withTopInt_sub_one_eq_top_iff _).mp this)
    · intro j
      have := hi0 j.succ (Finset.mem_univ _)
      rw [htop, top_le_iff] at this
      exact (AddValuation.top_iff _).mp this
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hne
  have hle : ∀ i, (a : WithTop ℤ) ≤ g i := fun i => ha ▸ hi0 i (Finset.mem_univ _)
  have hs1 : ((a + 1 : ℤ) : WithTop ℤ) ≤ D.μ (θ D.s) := (withTopInt_le_sub_one_iff a _).mp (hle 0)
  have hy1 : ∀ j, (a : WithTop ℤ) ≤ D.μ (θ (D.y j)) := fun j => hle j.succ
  have heq : D.μ (θ D.s) = ((a + 1 : ℤ) : WithTop ℤ) ∨ ∃ j, D.μ (θ (D.y j)) = (a : WithTop ℤ) := by
    rcases Fin.eq_zero_or_eq_succ i0 with h | ⟨j, h⟩
    · left; rw [h] at ha; exact (withTopInt_sub_one_eq_iff a _).mp ha.symm
    · right; rw [h] at ha; exact ⟨j, ha.symm⟩
  refine ⟨a, ⟨hs1, hy1⟩, heq, ?_, ?_⟩
  · intro f hf
    simpa using D.val_derivation_ge_add_of_coordinates θ a hs1 hy1 f hf
  · rcases heq with h | ⟨j, h⟩
    · refine ⟨D.s, D.s_ne_zero, ?_⟩
      rw [one_nsmul, one_nsmul, h, D.val_s_eq_one]; norm_cast; ring
    · refine ⟨D.y j, ?_, ?_⟩
      · intro h0; have := val_eq_zero_of_residually_independent D.μ D.y D.val_aeval_y_eq_zero j; rw [h0, AddValuation.map_zero] at this
        exact WithTop.top_ne_zero this
      · rw [one_nsmul, one_nsmul, h, val_eq_zero_of_residually_independent D.μ D.y D.val_aeval_y_eq_zero j, zero_add]

end DivisorialValuationCoordinates

end Foliation.Curves.GlobalStep
