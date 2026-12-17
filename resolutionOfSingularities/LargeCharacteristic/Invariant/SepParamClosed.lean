import LargeCharacteristic.Invariant.SepParamFinite

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

theorem sepClosed_mem {p : ℕ} [Fact p.Prime] {k C : Type*} [Field k] [CommRing C] [IsDomain C]
    [IsLocalRing C] [IsNoetherianRing C] [IsAdicComplete (maximalIdeal C) C] [CharP C p]
    (hdim : ringKrullDim C = 1) (Φ₀ Φ₁ : PowerSeries k →+* C) (hfin : Φ₀.Finite)
    (hX₀ : Φ₀ PowerSeries.X ∈ maximalIdeal C) (hX₀' : Φ₀ PowerSeries.X ≠ 0)
    (hX₁ : Φ₁ PowerSeries.X ∈ maximalIdeal C) (h : PowerSeries k)
    (hh : ∀ n, Φ₁ (PowerSeries.C (PowerSeries.coeff n h)) * Φ₁ PowerSeries.X ^ n ∈
      Subring.closure (Set.range Φ₀ ∪ Set.range fun c : C => c ^ p)) :
    Φ₁ h ∈ Subring.closure (Set.range Φ₀ ∪ Set.range fun c : C => c ^ p) := by
  classical
  set E := Subring.closure (Set.range Φ₀ ∪ Set.range fun c : C => c ^ p) with hE
  have hΦ₀E : ∀ a, Φ₀ a ∈ E := fun a => Subring.subset_closure (Or.inl ⟨a, rfl⟩)
  obtain ⟨K, hK⟩ : ∃ K, maximalIdeal C ^ K ≤ Ideal.span {Φ₀ PowerSeries.X} :=
    Ideal.exists_pow_le_of_le_radical_of_fg (sepFinite_radical_span hdim hX₀ hX₀').ge
      (IsNoetherian.noetherian _)
  have happrox : ∀ n : ℕ, ∃ e ∈ E, ∃ c : C, Φ₁ h - e = Φ₀ PowerSeries.X ^ n * c := by
    intro n
    let s : PowerSeries k := ∑ i ∈ Finset.range (K * n),
      PowerSeries.C (PowerSeries.coeff i h) * PowerSeries.X ^ i
    refine ⟨Φ₁ s, ?_, ?_⟩
    · simp only [s, map_sum, map_mul, map_pow]
      exact Subring.sum_mem _ fun i _ => hh i
    · have hdvd : (PowerSeries.X : PowerSeries k) ^ (K * n) ∣ h - s := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro m hm
        simp [s, map_sub, map_sum, Finset.sum_ite_eq, Finset.mem_range, hm]
      obtain ⟨q, hq⟩ := hdvd
      have hmem : Φ₁ h - Φ₁ s ∈ Ideal.span {Φ₀ PowerSeries.X} ^ n := by
        rw [← map_sub, hq, map_mul, map_pow, pow_mul]
        refine Ideal.mul_mem_right _ _ ?_
        have : (Φ₁ PowerSeries.X ^ K) ^ n ∈ (maximalIdeal C ^ K) ^ n :=
          Ideal.pow_mem_pow (Ideal.pow_mem_pow hX₁ K) n
        exact Ideal.pow_right_mono hK n this
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hmem
      obtain ⟨c, hc⟩ := hmem
      exact ⟨c, by rw [← hc, mul_comm]⟩
  let _ : Algebra (PowerSeries k) C := Φ₀.toAlgebra
  have : Module.Finite (PowerSeries k) C := hfin
  let E' : Submodule (PowerSeries k) C :=
    { carrier := (E : Set C)
      add_mem' := fun ha hb => E.add_mem ha hb
      zero_mem' := E.zero_mem
      smul_mem' := fun a c hc => by
        rw [Algebra.smul_def]
        exact E.mul_mem (hΦ₀E a) hc }
  have hkr := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := PowerSeries k) (M := C ⧸ E')
    (maximalIdeal (PowerSeries k)) (maximalIdeal.isMaximal _).ne_top
  have hXm : (PowerSeries.X : PowerSeries k) ∈ maximalIdeal (PowerSeries k) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.mem_span_singleton_self _
  have hmk : Submodule.Quotient.mk (p := E') (Φ₁ h) ∈ (⊥ : Submodule (PowerSeries k) (C ⧸ E')) := by
    rw [← hkr, Submodule.mem_iInf]
    intro n
    obtain ⟨e, he, c, hc⟩ := happrox n
    have hq : Submodule.Quotient.mk (p := E') (Φ₁ h) =
        (PowerSeries.X ^ n : PowerSeries k) • Submodule.Quotient.mk (p := E') c := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Algebra.smul_def]
      have he' : Φ₁ h - algebraMap (PowerSeries k) C (PowerSeries.X ^ n) * c = e := by
        rw [map_pow]
        change Φ₁ h - Φ₀ PowerSeries.X ^ n * c = e
        rw [← hc]
        ring
      rw [he']
      exact he
    rw [hq]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hXm n) Submodule.mem_top
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hmk
  exact hmk

end LargeCharacteristic
