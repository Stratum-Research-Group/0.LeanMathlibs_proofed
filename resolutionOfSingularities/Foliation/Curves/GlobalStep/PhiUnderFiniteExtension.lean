import Foliation.Curves.GlobalStep.DerivationOrderLowerBound
import Foliation.Curves.GlobalStep.LocalAlgebraStatements

namespace Foliation.Curves.GlobalStep
open GlobalStep

theorem nsmul_intCast_withTop (e : ℕ) (x : ℤ) : e • (x : WithTop ℤ) = (((e : ℤ) * x : ℤ) : WithTop ℤ) := by
  rw [← WithTop.coe_nsmul, nsmul_eq_mul]

theorem derivationOrderMulRamificationIndex : DerivationOrderMulRamificationIndex := by
  intro k K K'' _ _ _ _ _ _ _ _ _ hfg n b hb μ htriv s hs y hy μ'' e he hμ'' s'' hs'' θ θ'' hθ''
    a hphi
  let D : DivisorialValuationCoordinates k K := ⟨n, μ, htriv, s, hs, y, hy⟩
  have : FiniteDimensional D.coordinateField K := D.finiteDimensional_over_coordinateField hfg b hb
  have triv'' : ∀ c : k, c ≠ 0 → μ'' (algebraMap k K'' c) = 0 := by
    intro c hc
    rw [IsScalarTower.algebraMap_apply k K K'', hμ'', htriv c hc, smul_zero]
  have hy'' : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 →
      μ'' (MvPolynomial.aeval (algebraMap K K'' ∘ y) P) = 0 := by
    intro P hP
    rw [MvPolynomial.aeval_algebraMap_apply, hμ'', hy P hP, smul_zero]
  let D'' : DivisorialValuationCoordinates k K'' := ⟨n, μ'', triv'', s'', hs'', algebraMap K K'' ∘ y, hy''⟩
  have hfg'' : (⊤ : IntermediateField k K'').FG := by
    have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hfg
    have : Algebra.EssFiniteType k K'' := Algebra.EssFiniteType.comp k K K''
    exact IntermediateField.fg_top k K''
  have hb'' : IsTranscendenceBasis k (algebraMap K K'' ∘ b) := hb.algebraMap_comp
  have : FiniteDimensional D''.coordinateField K'' := D''.finiteDimensional_over_coordinateField hfg'' _ hb''

  obtain ⟨hlow, f0, hf0, hf0eq⟩ := hphi
  simp only [one_nsmul] at hlow hf0eq
  obtain ⟨b0, hb0⟩ := val_exists_intCast_of_ne_zero μ f0 hf0
  have hθ0 : θ'' ≠ 0 := by
    intro h
    have h1 := hθ'' f0
    rw [h, Derivation.zero_apply] at h1
    have : θ f0 = 0 := (algebraMap K K'').injective (by rw [← h1, map_zero])
    rw [this, AddValuation.map_zero, hb0] at hf0eq
    exact WithTop.top_ne_coe (a := b0 + a) (hf0eq.trans (by norm_cast))
  obtain ⟨a'', ⟨hs1, hy1⟩, heq, hphi''⟩ := D''.exists_orderOfDerivationEq_of_derivation_ne_zero θ'' hθ0
  suffices h : a'' = (e : ℤ) * a by rw [← h]; exact hphi''
  have hf0' : algebraMap K K'' f0 ≠ 0 := by simpa using hf0

  have hup : a'' ≤ (e : ℤ) * a := by
    have h1 := hphi''.1 (algebraMap K K'' f0) hf0'
    rw [one_nsmul, one_nsmul, hθ'', hμ'', hμ'', hf0eq, hb0, ← WithTop.coe_add, nsmul_intCast_withTop,
      nsmul_intCast_withTop, ← WithTop.coe_add] at h1
    have h2 := WithTop.coe_le_coe.mp h1
    nlinarith

  by_contra hne
  have hlt : a'' < (e : ℤ) * a := lt_of_le_of_ne hup hne
  have hyj : ∀ j, ((a'' + 1 : ℤ) : WithTop ℤ) ≤ μ'' (θ'' (algebraMap K K'' (y j))) := by
    intro j
    have hy0 : μ (y j) = 0 := val_eq_zero_of_residually_independent μ y hy j
    have h1 := hlow (y j) (by intro h0; rw [h0, AddValuation.map_zero] at hy0; exact WithTop.top_ne_zero hy0)
    rw [hy0, zero_add] at h1
    rw [hθ'', hμ'']
    calc ((a'' + 1 : ℤ) : WithTop ℤ) ≤ (((e : ℤ) * a : ℤ) : WithTop ℤ) := by
          exact_mod_cast (by omega : a'' + 1 ≤ (e : ℤ) * a)
      _ = e • (a : WithTop ℤ) := (nsmul_intCast_withTop e a).symm
      _ ≤ e • μ (θ (y j)) := nsmul_le_nsmul_right h1 e
  have hss : μ'' (θ'' s'') = ((a'' + 1 : ℤ) : WithTop ℤ) := by
    rcases heq with h | ⟨j, h⟩
    · exact h
    · exfalso
      have := hyj j
      change ((a'' + 1 : ℤ) : WithTop ℤ) ≤ μ'' (θ'' ((algebraMap K K'' ∘ y) j)) at this
      rw [h] at this
      have := WithTop.coe_le_coe.mp this
      omega

  have hs''0 : s'' ≠ 0 := ne_zero_of_val_eq_one μ'' s'' hs''
  have hse : μ'' (algebraMap K K'' s) = ((e : ℤ) : WithTop ℤ) := by
    rw [hμ'', hs]; simp
  set u := algebraMap K K'' s / s'' ^ e with hu
  have hsu : algebraMap K K'' s = s'' ^ e * u := by
    rw [hu, mul_div_cancel₀ _ (pow_ne_zero e hs''0)]
  have hμu : μ'' u = 0 := by
    rw [hu, μ''.map_div, hse, val_pow_of_val_eq_one μ'' s'' hs'' e]
    rw [← WithTop.LinearOrderedAddCommGroup.coe_sub, sub_self]; rfl
  have hθu : ((a'' + 1 : ℤ) : WithTop ℤ) ≤ μ'' (θ'' u) :=
    D''.val_derivation_ge_of_coordinates θ'' (a'' + 1) hss.ge hyj u hμu.ge

  have he0 : μ'' ((e : K'')) = 0 := by
    rw [show (e : K'') = algebraMap k K'' (e : k) by simp]
    exact triv'' _ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp he))

  have hval : μ'' (θ'' (algebraMap K K'' s)) = (((e : ℤ) + a'' : ℤ) : WithTop ℤ) := by
    rw [hsu, θ''.leibniz, θ''.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
    have h2 : μ'' (u * ((e : K'') * (s'' ^ (e - 1) * θ'' s''))) = (((e : ℤ) + a'' : ℤ) : WithTop ℤ) := by
      rw [μ''.map_mul, μ''.map_mul, μ''.map_mul, hμu, he0, val_pow_of_val_eq_one μ'' s'' hs'' (e - 1), hss,
        zero_add, zero_add, ← WithTop.coe_add]
      congr 1
      rw [Nat.cast_sub he]; ring
    rw [add_comm, μ''.map_add_eq_of_lt_left, h2]
    rw [h2, μ''.map_mul, val_pow_of_val_eq_one μ'' s'' hs'' e]
    calc (((e : ℤ) + a'' : ℤ) : WithTop ℤ) < (((e : ℤ) + (a'' + 1) : ℤ) : WithTop ℤ) := by
          exact_mod_cast (by omega : (e : ℤ) + a'' < (e : ℤ) + (a'' + 1))
      _ = ((e : ℤ) : WithTop ℤ) + ((a'' + 1 : ℤ) : WithTop ℤ) := by norm_cast
      _ ≤ ((e : ℤ) : WithTop ℤ) + μ'' (θ'' u) := add_le_add_right hθu _

  have hlows := hlow s (ne_zero_of_val_eq_one μ s hs)
  rw [hs] at hlows
  have hge : (((e : ℤ) * (1 + a) : ℤ) : WithTop ℤ) ≤ μ'' (θ'' (algebraMap K K'' s)) := by
    rw [hθ'', hμ'', ← nsmul_intCast_withTop]
    refine nsmul_le_nsmul_right ?_ e
    calc ((1 + a : ℤ) : WithTop ℤ) = 1 + (a : WithTop ℤ) := by norm_cast
      _ ≤ μ (θ s) := hlows
  rw [hval] at hge
  have := WithTop.coe_le_coe.mp hge
  nlinarith

end Foliation.Curves.GlobalStep
