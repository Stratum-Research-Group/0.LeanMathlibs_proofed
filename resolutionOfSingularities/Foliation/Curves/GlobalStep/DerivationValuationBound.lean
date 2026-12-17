import Foliation.Curves.GlobalStep.ValuationRingUnramified

namespace Foliation.Curves.GlobalStep
open MvPolynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem val_zpow_of_val_eq_one (μ : AddValuation K (WithTop ℤ)) (s : K) (hs : μ s = 1) (e : ℤ) :
    μ (s ^ e) = (e : WithTop ℤ) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg e
  · rw [zpow_natCast, val_pow_of_val_eq_one μ s hs]
  · rw [zpow_neg, zpow_natCast, μ.map_inv, val_pow_of_val_eq_one μ s hs]; norm_cast

namespace DivisorialValuationCoordinates

variable (D : DivisorialValuationCoordinates k K)

def valuationGeSubmodule (c : ℤ) : Submodule D.valuationSubalgebra K where
  carrier := {x | (c : WithTop ℤ) ≤ D.μ x}
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (D.μ.map_add _ _)
  zero_mem' := by show (c : WithTop ℤ) ≤ D.μ 0; simp
  smul_mem' o x hx := by
    show (c : WithTop ℤ) ≤ D.μ ((o : K) * x)
    rw [D.μ.map_mul]; exact le_trans hx (le_add_of_nonneg_left o.2)

theorem mem_valuationGeSubmodule (c : ℤ) (x : K) : x ∈ D.valuationGeSubmodule c ↔ (c : WithTop ℤ) ≤ D.μ x := Iff.rfl

theorem mul_mem_valuationGeSubmodule {c : ℤ} {o x : K} (ho : 0 ≤ D.μ o) (hx : x ∈ D.valuationGeSubmodule c) : o * x ∈ D.valuationGeSubmodule c :=
  (D.valuationGeSubmodule c).smul_mem (⟨o, ho⟩ : D.valuationSubalgebra) hx

theorem smul_mem_valuationGeSubmodule {c : ℤ} {o x : K} (ho : 0 ≤ D.μ o) (hx : x ∈ D.valuationGeSubmodule c) : o • x ∈ D.valuationGeSubmodule c := by
  rw [smul_eq_mul]; exact D.mul_mem_valuationGeSubmodule ho hx

theorem val_coordinates_nonneg (i : Fin (D.n + 1)) : 0 ≤ D.μ (D.coordinates i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · show 0 ≤ D.μ D.s; rw [D.val_s_eq_one]; norm_num
  · show 0 ≤ D.μ (D.y j); rw [val_eq_zero_of_residually_independent D.μ D.y D.val_aeval_y_eq_zero j]

theorem derivation_aeval_mem_valuationGeSubmodule (θ : Derivation k K K) (c : ℤ) (hz : ∀ i, θ (D.coordinates i) ∈ D.valuationGeSubmodule c)
    (P : MvPolynomial (Fin (D.n + 1)) k) : θ (aeval D.coordinates P) ∈ D.valuationGeSubmodule c := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, θ.map_algebraMap]; exact zero_mem _
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X, θ.leibniz]
    exact add_mem (D.smul_mem_valuationGeSubmodule (D.val_aeval_coordinates_nonneg p) (hz i)) (D.smul_mem_valuationGeSubmodule (D.val_coordinates_nonneg i) hp)

theorem derivation_mem_valuationGeSubmodule_of_mem_coordinateValuationRing (θ : Derivation k K K) (c : ℤ) (hz : ∀ i, θ (D.coordinates i) ∈ D.valuationGeSubmodule c)
    (a : K) (ha : a ∈ D.coordinateValuationRing) : θ a ∈ D.valuationGeSubmodule c := by
  by_cases ha0 : a = 0
  · rw [ha0, map_zero]; exact zero_mem _
  obtain ⟨haF, haμ⟩ := (D.mem_coordinateValuationRing a).mp ha
  obtain ⟨e, P, T, hP, hT, rfl⟩ := D.eq_zpow_mul_div_of_mem_coordinateField a haF ha0
  have hT0 := D.ne_zero_of_val_eq_zero hT
  have hPT : D.μ (aeval D.coordinates P / aeval D.coordinates T) = 0 := by
    rw [D.μ.map_div, hP, hT, sub_zero]
  have he : 0 ≤ e := by
    rw [D.μ.map_mul, hPT, add_zero, val_zpow_of_val_eq_one D.μ D.s D.val_s_eq_one] at haμ
    exact_mod_cast haμ
  lift e to ℕ using he with m
  rw [zpow_natCast, θ.leibniz, θ.leibniz_pow, θ.leibniz_div]
  have hs0 : 0 ≤ D.μ D.s := by rw [D.val_s_eq_one]; norm_num
  have hTinv : 0 ≤ D.μ ((aeval D.coordinates T)⁻¹ ^ 2) := by
    rw [D.μ.map_pow, D.μ.map_inv, hT]; simp
  refine add_mem (D.smul_mem_valuationGeSubmodule (D.μ.map_pow D.s m ▸ nsmul_nonneg hs0 m) ?_) ?_
  · refine D.smul_mem_valuationGeSubmodule hTinv (sub_mem (D.smul_mem_valuationGeSubmodule (by rw [hT]) (D.derivation_aeval_mem_valuationGeSubmodule θ c hz P))
      (D.smul_mem_valuationGeSubmodule (by rw [hP]) (D.derivation_aeval_mem_valuationGeSubmodule θ c hz T)))
  · exact D.smul_mem_valuationGeSubmodule (by rw [hPT])
      (nsmul_mem (D.smul_mem_valuationGeSubmodule (D.μ.map_pow D.s _ ▸ nsmul_nonneg hs0 _) (hz 0)) m)

variable [CharZero k] [FiniteDimensional D.coordinateField K]

def quotientDerivation (θ : Derivation k K K) (c : ℤ) (hz : ∀ i, θ (D.coordinates i) ∈ D.valuationGeSubmodule c) :
    Derivation D.coordinateValuationRing D.valuationSubalgebra (K ⧸ D.valuationGeSubmodule c) where
  toFun x := Submodule.Quotient.mk (θ (x : K))
  map_add' x y := by
    show Submodule.Quotient.mk (θ ((x : K) + y)) = _
    rw [map_add, Submodule.Quotient.mk_add]
  map_smul' a x := by
    show Submodule.Quotient.mk (θ ((a : K) * x)) = a • Submodule.Quotient.mk (θ (x : K))
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, θ.leibniz]
    have : (a • θ (x : K) : K) = (a : K) * θ x := rfl
    rw [this, smul_eq_mul, smul_eq_mul, add_sub_cancel_left]
    exact D.mul_mem_valuationGeSubmodule x.2 (D.derivation_mem_valuationGeSubmodule_of_mem_coordinateValuationRing θ c hz a a.2)
  map_one_eq_zero' := by
    show Submodule.Quotient.mk (θ ((1 : D.valuationSubalgebra) : K)) = 0
    rw [OneMemClass.coe_one, θ.map_one_eq_zero, Submodule.Quotient.mk_zero]
  leibniz' a b := by
    show Submodule.Quotient.mk (θ ((a : K) * b)) =
      a • Submodule.Quotient.mk (θ (b : K)) + b • Submodule.Quotient.mk (θ (a : K))
    rw [θ.leibniz, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_add]
    rfl

theorem val_derivation_ge_of_coordinates (θ : Derivation k K K) (c : ℤ) (h1 : (c : WithTop ℤ) ≤ D.μ (θ D.s))
    (h2 : ∀ j, (c : WithTop ℤ) ≤ D.μ (θ (D.y j))) (f : K) (hf : 0 ≤ D.μ f) :
    (c : WithTop ℤ) ≤ D.μ (θ f) := by
  have hz : ∀ i, θ (D.coordinates i) ∈ D.valuationGeSubmodule c := fun i => Fin.cases h1 h2 i
  have := (D.quotientDerivation θ c hz).liftKaehlerDifferential_comp_D ⟨f, hf⟩
  rw [Subsingleton.elim (KaehlerDifferential.D D.coordinateValuationRing D.valuationSubalgebra ⟨f, hf⟩) 0, map_zero] at this
  exact (Submodule.Quotient.mk_eq_zero _).mp this.symm

end DivisorialValuationCoordinates

end Foliation.Curves.GlobalStep
