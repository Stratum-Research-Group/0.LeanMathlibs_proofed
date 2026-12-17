import Foliation.Curves.Local.Derivations.LocalDerivationStatements
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure

universe u

namespace Foliation.Curves.Local.Derivations

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem exists_unit_pow_eq_of_isAlgClosed [IsAlgClosed Ω] (u : Ωˣ) {n : ℕ} (hn : n ≠ 0) :
    ∃ z : Ωˣ, z ^ n = u := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : Ω) (Nat.pos_of_ne_zero hn)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at hz
    exact u.ne_zero hz.symm
  exact ⟨Units.mk0 z hz0, Units.ext (by simp [hz])⟩

@[instance_reducible]
noncomputable def divisibleByAdditiveUnits [IsAlgClosed Ω] : DivisibleBy (Additive Ωˣ) ℕ where
  div a n := by
    classical
    exact if hn : n = 0 then 0 else Additive.ofMul (exists_unit_pow_eq_of_isAlgClosed (Additive.toMul a) hn).choose
  div_zero a := by simp
  div_cancel {n} a hn := by
    simp only [hn, dite_false]
    rw [← ofMul_pow, (exists_unit_pow_eq_of_isAlgClosed (Additive.toMul a) hn).choose_spec, ofMul_toMul]

theorem exists_ratAddHom_units_map_one [IsAlgClosed Ω] (u : Ωˣ) :
    ∃ φ : ℚ →+ Additive Ωˣ, φ 1 = Additive.ofMul u := by
  let := divisibleByAdditiveUnits (Ω := Ω)
  let : DivisibleBy (Additive Ωˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨φ, hφ⟩ := (Module.Baer.of_divisible (Additive Ωˣ)).extension_property_addMonoidHom
    (Int.castAddHom ℚ) Int.cast_injective (zmultiplesHom _ (Additive.ofMul u))
  refine ⟨φ, ?_⟩
  have := congrArg (fun g => g 1) hφ
  simpa using this

theorem ratAddHom_units_pow_den_eq_zpow_num (φ : ℚ →+ Additive Ωˣ) (u : Ωˣ) (h1 : φ 1 = Additive.ofMul u) (q : ℚ) :
    ((Additive.toMul (φ q) : Ωˣ) : Ω) ^ (q.den : ℤ) = (u : Ω) ^ q.num := by
  have hkey : (q.den : ℤ) • φ q = q.num • φ 1 := by
    rw [← map_zsmul, ← map_zsmul]
    congr 1
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_one, Int.cast_natCast, mul_comm]
    exact Rat.mul_den_eq_num q
  rw [h1] at hkey
  have := congrArg (fun a : Additive Ωˣ => ((Additive.toMul a : Ωˣ) : Ω)) hkey
  simpa [toMul_zsmul, Units.val_zpow_eq_zpow_val] using this

theorem addValReal_ratAddHom_units_eq_mul (φ : ℚ →+ Additive Ωˣ) (u : Ωˣ) (h1 : φ 1 = Additive.ofMul u) (q : ℚ) :
    addValReal (((Additive.toMul (φ q) : Ωˣ)) : Ω) = (q : ℝ) * addValReal (u : Ω) := by
  have hpow := ratAddHom_units_pow_den_eq_zpow_num φ u h1 q
  have hn := congrArg (fun a : Ω => Real.log ‖a‖) hpow
  simp only [norm_zpow, Real.log_zpow] at hn
  unfold addValReal
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hq : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
  rw [hq]
  field_simp
  push_cast at hn
  linarith

variable (K : IntermediateField k Ω)

theorem exists_divisibleValueGroup_section_of_isStandardSetup (h : IsStandardSetup K) {r : ℕ} (x : Fin r → Ω) (hxm : ∀ i, x i ∈ K) (hx0 : ∀ i, x i ≠ 0)
    (hli : LinearIndependent ℚ (fun i => addValReal (x i)))
    (hsp : ∀ γ ∈ divisibleValueGroup K, γ ∈ Submodule.span ℚ (Set.range fun i => addValReal (x i))) :
    ∃ xpow : ℝ → Ω, (∀ γ ∈ divisibleValueGroup K, ∀ δ ∈ divisibleValueGroup K, xpow (γ + δ) = xpow γ * xpow δ) ∧
      (∀ i, xpow (addValReal (x i)) = x i) ∧ (∀ γ ∈ divisibleValueGroup K, xpow γ ∈ algClosureInCompletion K) ∧
      (∀ γ ∈ divisibleValueGroup K, xpow γ ≠ 0) ∧ (∀ γ ∈ divisibleValueGroup K, addValReal (xpow γ) = γ) := by
  classical
  have : IsAlgClosed Ω := h.2.2.isAlgClosed

  have hmem : ∀ i, addValReal (x i) ∈ divisibleValueGroup K := fun i =>
    Submodule.subset_span ⟨x i, ⟨hxm i, hx0 i⟩, rfl⟩
  let v : Fin r → divisibleValueGroup K := fun i => ⟨addValReal (x i), hmem i⟩
  have hvli : LinearIndependent ℚ v :=
    LinearIndependent.of_comp (divisibleValueGroup K).subtype (by simpa [v, Function.comp_def] using hli)
  have hvsp : ⊤ ≤ Submodule.span ℚ (Set.range v) := by
    rintro γ -
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hsp γ γ.2)
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨c, ?_⟩
    apply Subtype.ext
    simp [v, hc]
  let b : Module.Basis (Fin r) ℚ (divisibleValueGroup K) := Module.Basis.mk hvli hvsp
  have hb : ∀ i, b i = v i := fun i => by simp [b]

  let ux : Fin r → Ωˣ := fun i => Units.mk0 (x i) (hx0 i)
  choose φ hφ using fun i => exists_ratAddHom_units_map_one (ux i)
  let S : ℝ → Additive Ωˣ := fun γ =>
    if hγ : γ ∈ divisibleValueGroup K then ∑ i, φ i (b.repr ⟨γ, hγ⟩ i) else 0
  let xp : ℝ → Ω := fun γ => ((Additive.toMul (S γ) : Ωˣ) : Ω)
  have hxp : ∀ γ (hγ : γ ∈ divisibleValueGroup K),
      xp γ = ∏ i, ((Additive.toMul (φ i (b.repr ⟨γ, hγ⟩ i)) : Ωˣ) : Ω) := by
    intro γ hγ
    simp only [xp, S, dif_pos hγ, toMul_sum, Units.coe_prod]
  refine ⟨xp, ?_, ?_, ?_, ?_, ?_⟩
  · intro γ hγ δ hδ
    have hγδ : γ + δ ∈ divisibleValueGroup K := add_mem hγ hδ
    rw [hxp _ hγδ, hxp _ hγ, hxp _ hδ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : (⟨γ + δ, hγδ⟩ : divisibleValueGroup K) = ⟨γ, hγ⟩ + ⟨δ, hδ⟩ := rfl
    rw [this, map_add, Finsupp.add_apply, map_add, toMul_add, Units.val_mul]
  · intro i
    rw [hxp _ (hmem i)]
    have : (⟨addValReal (x i), hmem i⟩ : divisibleValueGroup K) = b i := by rw [hb]
    rw [this, b.repr_self]
    rw [Finset.prod_eq_single i]
    · simp [hφ, ux]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · intro γ hγ
    rw [hxp _ hγ]
    refine prod_mem fun i _ => ?_
    have hpow := ratAddHom_units_pow_den_eq_zpow_num (φ i) (ux i) (hφ i) (b.repr ⟨γ, hγ⟩ i)
    refine mem_relAlgClosure_of_pow (E := K) (b.repr ⟨γ, hγ⟩ i).den_pos ?_
    rw [← zpow_natCast, hpow]
    exact zpow_mem (hxm i) _
  · intro γ _
    exact Units.ne_zero _
  · intro γ hγ
    rw [hxp _ hγ]
    unfold addValReal
    rw [norm_prod, Real.log_prod (fun i _ => by simp), ← Finset.sum_neg_distrib]
    have h2 : ∀ i, -Real.log ‖((Additive.toMul (φ i (b.repr ⟨γ, hγ⟩ i)) : Ωˣ) : Ω)‖ =
        (b.repr ⟨γ, hγ⟩ i : ℝ) * addValReal (x i) := by
      intro i
      have := addValReal_ratAddHom_units_eq_mul (φ i) (ux i) (hφ i) (b.repr ⟨γ, hγ⟩ i)
      simpa [addValReal, ux] using this
    simp only [h2]
    have hs := b.sum_repr ⟨γ, hγ⟩
    have := congrArg (fun g : divisibleValueGroup K => (g : ℝ)) hs
    simp only [Submodule.coe_sum, Submodule.coe_smul, hb, v] at this
    refine Eq.trans ?_ this
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Rat.smul_def]

end Foliation.Curves.Local.Derivations
