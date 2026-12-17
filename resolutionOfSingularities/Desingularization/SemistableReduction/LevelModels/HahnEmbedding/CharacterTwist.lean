import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.HahnEmbedding.UnitCharacters
open Polynomial
universe u
namespace Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding

variable {κ : Type u} [Field κ]

noncomputable def characterTwistFun (χ : Multiplicative ℝ →* κˣ) (x : HahnSeries ℝ κ) : HahnSeries ℝ κ where
  coeff γ := (χ (Multiplicative.ofAdd γ) : κ) * x.coeff γ
  isPWO_support' := x.isPWO_support.mono (fun γ hγ => by
    rw [Function.mem_support] at hγ
    exact (HahnSeries.mem_support _ _).2 (right_ne_zero_of_mul hγ))

theorem coeff_characterTwistFun (χ : Multiplicative ℝ →* κˣ) (x : HahnSeries ℝ κ) (γ : ℝ) :
    (characterTwistFun χ x).coeff γ = (χ (Multiplicative.ofAdd γ) : κ) * x.coeff γ := rfl

theorem support_characterTwistFun (χ : Multiplicative ℝ →* κˣ) (x : HahnSeries ℝ κ) : (characterTwistFun χ x).support = x.support := by
  ext γ
  rw [HahnSeries.mem_support, HahnSeries.mem_support, coeff_characterTwistFun]
  exact ⟨right_ne_zero_of_mul, fun h => mul_ne_zero (Units.ne_zero _) h⟩

noncomputable def characterTwist (χ : Multiplicative ℝ →* κˣ) : HahnSeries ℝ κ →+* HahnSeries ℝ κ where
  toFun := characterTwistFun χ
  map_one' := by
    ext γ
    rw [coeff_characterTwistFun, HahnSeries.coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  map_mul' x y := by
    ext γ
    rw [coeff_characterTwistFun, HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
    have hS : Finset.antidiagonal (characterTwistFun χ x).isPWO_support (characterTwistFun χ y).isPWO_support γ =
        Finset.antidiagonal x.isPWO_support y.isPWO_support γ := by
      ext ij
      simp only [Finset.mem_antidiagonal, support_characterTwistFun]
    rw [hS]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have h := (Finset.mem_antidiagonal.1 hij).2.2
    rw [coeff_characterTwistFun, coeff_characterTwistFun, ← h, ofAdd_add, map_mul, Units.val_mul]
    ring
  map_zero' := by
    ext γ
    rw [coeff_characterTwistFun]; simp
  map_add' x y := by
    ext γ
    rw [coeff_characterTwistFun, HahnSeries.coeff_add, HahnSeries.coeff_add, coeff_characterTwistFun, coeff_characterTwistFun, mul_add]

theorem coeff_characterTwist (χ : Multiplicative ℝ →* κˣ) (x : HahnSeries ℝ κ) (γ : ℝ) :
    (characterTwist χ x).coeff γ = (χ (Multiplicative.ofAdd γ) : κ) * x.coeff γ := rfl

theorem characterTwist_eq_self (χ : Multiplicative ℝ →* κˣ) (x : HahnSeries ℝ κ)
    (h : ∀ γ, x.coeff γ ≠ 0 → χ (Multiplicative.ofAdd γ) = 1) : characterTwist χ x = x := by
  ext γ
  rw [coeff_characterTwist]
  by_cases h0 : x.coeff γ = 0
  · rw [h0, mul_zero]
  · rw [h γ h0]; simp

theorem infinite_units (κ : Type u) [Field κ] [IsAlgClosed κ] : Infinite κˣ := by
  have : Infinite κ := IsAlgClosed.instInfinite
  have h : ({0}ᶜ : Set κ).Infinite := (Set.finite_singleton (0 : κ)).infinite_compl
  have : Infinite {a : κ // a ≠ 0} := h.to_subtype
  exact (unitsEquivNeZero (G₀ := κ)).infinite_iff.2 this

theorem exists_rat_of_coeff_ne_zero_of_root [IsAlgClosed κ] (x : HahnSeries ℝ κ) (h : (HahnSeries ℝ κ)[X]) (h0 : h ≠ 0)
    (hfix : ∀ χ : Multiplicative ℝ →* κˣ, χ (Multiplicative.ofAdd 1) = 1 → h.map (characterTwist χ) = h) (hx : h.eval x = 0)
    (γ₀ : ℝ) (hγ : x.coeff γ₀ ≠ 0) : ∃ q : ℚ, γ₀ = (q : ℝ) := by
  by_contra hno
  have hirr : Irrational γ₀ := by
    rintro ⟨q, hq⟩
    exact hno ⟨q, hq.symm⟩
  have hrootN : ∀ (u : κˣ) (n : ℕ), n ≠ 0 → ∃ v : κˣ, v ^ n = u := by
    intro u n hn
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : κ) (Nat.pos_of_ne_zero hn)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hn] at hz
      exact u.ne_zero hz.symm
    exact ⟨Units.mk0 z hz0, Units.ext (by simp [hz])⟩
  have hrootZ : ∀ (u : κˣ) (n : ℤ), n ≠ 0 → ∃ v : κˣ, v ^ n = u := by
    intro u n hn
    obtain ⟨v, hv⟩ := hrootN u n.natAbs (Int.natAbs_ne_zero.2 hn)
    rcases Int.natAbs_eq n with e | e
    · refine ⟨v, ?_⟩
      rw [e, zpow_natCast, hv]
    · refine ⟨v⁻¹, ?_⟩
      rw [e, zpow_neg, zpow_natCast, inv_pow, inv_inv, hv]
  letI : DivisibleBy (Additive κˣ) ℤ :=
    { div := fun a n => if hn : n = 0 then 0
        else Additive.ofMul (Classical.choose (hrootZ (Additive.toMul a) n hn))
      div_zero := fun a => dif_pos rfl
      div_cancel := by
        intro n a hn
        rw [dif_neg hn, ← ofMul_zpow, Classical.choose_spec (hrootZ (Additive.toMul a) n hn)]
        rfl }
  have hB : Module.Baer ℤ (Additive κˣ) := Module.Baer.of_divisible _
  let i : ℤ × ℤ →ₗ[ℤ] ℝ :=
    { toFun := fun p => (p.1 : ℝ) + (p.2 : ℝ) * γ₀
      map_add' := by
        intro p q
        simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
        ring
      map_smul' := by
        intro c p
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
        simp only [smul_eq_mul]
        simp only [zsmul_eq_mul, Int.cast_mul]
        ring }
  have hi : Function.Injective i := by
    intro p q hpq
    have e : ((p.1 : ℝ) + (p.2 : ℝ) * γ₀) = (q.1 : ℝ) + (q.2 : ℝ) * γ₀ := hpq
    have h2 : p.2 = q.2 := by
      by_contra hne
      have hne' : ((p.2 : ℝ) - q.2) ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast hne
      apply hirr
      refine ⟨((q.1 - p.1 : ℤ) : ℚ) / ((p.2 - q.2 : ℤ) : ℚ), ?_⟩
      push_cast
      rw [div_eq_iff hne']
      linear_combination -e
    have h1 : p.1 = q.1 := by
      rw [h2] at e
      exact_mod_cast (add_right_cancel e)
    exact Prod.ext h1 h2
  have hchar : ∀ l : κˣ, ∃ χ : Multiplicative ℝ →* κˣ,
      χ (Multiplicative.ofAdd 1) = 1 ∧ χ (Multiplicative.ofAdd γ₀) = l := by
    intro l
    let f : ℤ × ℤ →ₗ[ℤ] Additive κˣ :=
      { toFun := fun p => p.2 • Additive.ofMul l
        map_add' := by
          intro p q
          simp only [Prod.snd_add, add_smul]
        map_smul' := by
          intro c p
          simp only [Prod.smul_snd, smul_eq_mul, mul_smul, RingHom.id_apply] }
    obtain ⟨g, hg⟩ := Module.Baer.extension_property hB i hi f
    have h1 : g 1 = 0 := by
      have := LinearMap.congr_fun hg (1, 0)
      simp only [LinearMap.comp_apply] at this
      change g (((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * γ₀) = (0 : ℤ) • Additive.ofMul l at this
      simpa using this
    have h2 : g γ₀ = Additive.ofMul l := by
      have := LinearMap.congr_fun hg (0, 1)
      simp only [LinearMap.comp_apply] at this
      change g (((0 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * γ₀) = (1 : ℤ) • Additive.ofMul l at this
      simpa using this
    refine ⟨{ toFun := fun z => Additive.toMul (g (Multiplicative.toAdd z)),
              map_one' := ?_, map_mul' := ?_ }, ?_, ?_⟩
    · simp
    · intro a b
      simp
    · show Additive.toMul (g (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℝ)))) = 1
      rw [toAdd_ofAdd, h1]
      rfl
    · show Additive.toMul (g (Multiplicative.toAdd (Multiplicative.ofAdd γ₀))) = l
      rw [toAdd_ofAdd, h2]
      rfl
  choose χ hχ1 hχ using hchar
  have hroot : ∀ l, characterTwist (χ l) x ∈ {z | h.IsRoot z} := by
    intro l
    show h.eval (characterTwist (χ l) x) = 0
    conv_lhs => rw [← hfix (χ l) (hχ1 l)]
    rw [eval_map, eval₂_at_apply, hx, map_zero]
  have hinj : Function.Injective (fun l => characterTwist (χ l) x) := by
    intro l l' hll
    have := congrArg (fun z : HahnSeries ℝ κ => z.coeff γ₀) hll
    simp only [coeff_characterTwist, hχ] at this
    exact Units.ext (mul_right_cancel₀ hγ this)
  have := infinite_units κ
  exact Set.infinite_of_injective_forall_mem hinj hroot (Polynomial.finite_setOfPred_isRoot h0)

end Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding
