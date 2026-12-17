import LargeCharacteristic.LimitLemma.SemilinearRing

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries

universe u

namespace Setting

variable {p n : ℕ} (S : Setting.{u} p n)

theorem semilinearLam_pow_mul_mem (z : S.K') :
    ∃ m : ℕ, ∃ w : S.Oint, S.semilinearLam ^ m * z = (w : S.K') := by
  obtain ⟨y, hy0, hy⟩ :=
    exists_integral_multiples (PowerSeries S.k) (LaurentSeries S.k) (L := S.K') {z}
  have hyz := hy z (Finset.mem_singleton_self z)
  obtain ⟨U, hU⟩ := PowerSeries.isUnit_divided_by_X_pow_order hy0
  have hyu : PowerSeries.X ^ y.order.toNat * PowerSeries.divXPowOrder y = y :=
    PowerSeries.X_pow_order_mul_divXPowOrder
  set v := y.order.toNat with hv
  rw [← hU] at hyu
  have hint : IsIntegral (PowerSeries S.k) ((PowerSeries.X ^ v : PowerSeries S.k) • z) := by
    have e : (PowerSeries.X ^ v : PowerSeries S.k) • z = (↑U⁻¹ : PowerSeries S.k) • (y • z) := by
      rw [smul_smul]
      congr 1
      rw [← hyu, mul_comm (PowerSeries.X ^ v), ← mul_assoc, Units.inv_mul, one_mul]
    rw [e]
    exact hyz.smul _
  refine ⟨v, ⟨_, hint⟩, ?_⟩
  simp [semilinearLam, Algebra.smul_def, map_pow]

theorem semilinearTheta_pow_linearIndependent [Fact p.Prime] (e : ℕ) :
    LinearIndependent (LaurentSeries S.k) (fun i => S.semilinearTheta i ^ (p ^ e)) := by
  have := S.semilinearLaurent_charP
  have : ExpChar (LaurentSeries S.k) p := ExpChar.prime (Fact.out : p.Prime)
  have h1 : LinearIndependent (PowerSeries S.k) S.semilinearTheta := by
    have h0 := S.semilinearBasis.linearIndependent
    exact h0.map' (integralClosure (PowerSeries S.k) S.K').val.toLinearMap
      (LinearMap.ker_eq_bot_of_injective Subtype.val_injective)
  have h2 : LinearIndependent (LaurentSeries S.k) S.semilinearTheta :=
    (LinearIndependent.iff_fractionRing (PowerSeries S.k) (LaurentSeries S.k)).mp h1
  exact h2.map_pow_expChar_pow_of_isSeparable p e

theorem semilinearTheta_qform [Fact p.Prime] (e : ℕ) :
    ∃ N : ℕ, ∃ d : Fin S.semilinearRank → Fin S.semilinearRank → PowerSeries S.k,
      ∀ i, S.semilinearLam ^ N * S.semilinearTheta i =
        ∑ j, algebraMap (PowerSeries S.k) S.K' (d i j) * S.semilinearTheta j ^ (p ^ e) := by
  classical
  have := S.semilinearLaurent_charP
  have : ExpChar (LaurentSeries S.k) p := ExpChar.prime (Fact.out : p.Prime)
  set L := LaurentSeries S.k
  set A := PowerSeries S.k
  have hmap : ∀ x : A, algebraMap A S.K' x = algebraMap L S.K' (algebraMap A L x) :=
    fun x => IsScalarTower.algebraMap_apply A L S.K' x
  have hlam : S.semilinearLam = algebraMap L S.K' (algebraMap A L PowerSeries.X) := hmap _
  have hspan : Submodule.span L (Set.range S.semilinearTheta) = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    obtain ⟨m, w, hw⟩ := S.semilinearLam_pow_mul_mem z
    have hne : S.semilinearLam ^ m ≠ 0 := pow_ne_zero _ S.semilinearLam_ne_zero
    have hz : z = ∑ l, (algebraMap A L (S.semilinearBasis.repr w l) /
        algebraMap A L PowerSeries.X ^ m) • S.semilinearTheta l := by
      have h1 : z = (w : S.K') / S.semilinearLam ^ m := by
        rw [← hw, mul_div_cancel_left₀ _ hne]
      rw [h1, S.semilinearTheta_decomp w, Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def, map_div₀, map_pow, ← hlam, ← hmap]
      ring
    rw [hz]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hspan' := Field.span_map_pow_expChar_pow_eq_top_of_isSeparable p e hspan
  have hmem : ∀ i, S.semilinearTheta i ∈
      Submodule.span L (Set.range fun j => S.semilinearTheta j ^ (p ^ e)) := by
    intro i
    rw [hspan']
    trivial
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun L).mp (hmem i)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A)
    (Finset.univ : Finset (Fin S.semilinearRank × Fin S.semilinearRank))
    (fun ij => a ij.1 ij.2)
  have hb0 : (b : A) ≠ 0 := nonZeroDivisors.ne_zero b.2
  obtain ⟨U, hU⟩ := PowerSeries.isUnit_divided_by_X_pow_order hb0
  have hbu : (PowerSeries.X ^ (b : A).order.toNat * PowerSeries.divXPowOrder (b : A) : A) = (b : A) :=
    PowerSeries.X_pow_order_mul_divXPowOrder
  set v := (b : A).order.toNat with hv
  rw [← hU] at hbu
  have hint : ∀ i j, ∃ r : A, algebraMap A L r = (PowerSeries.X ^ v : A) • a i j := by
    intro i j
    obtain ⟨r, hr⟩ := hb (i, j) (Finset.mem_univ _)
    refine ⟨(↑U⁻¹ : A) * r, ?_⟩
    rw [map_mul, hr, ← hbu, Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_mul,
      mul_comm (PowerSeries.X ^ v), ← mul_assoc, Units.inv_mul, one_mul]
  choose d hd using hint
  refine ⟨v, d, fun i => ?_⟩
  conv_lhs => rw [← ha i]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hmap, hd, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, map_pow, ← hlam]
  ring

end Setting

end LimitLemma

end LargeCharacteristic

end
