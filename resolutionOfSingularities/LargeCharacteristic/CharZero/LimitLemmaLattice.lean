import Mathlib

noncomputable section

namespace LargeCharacteristic.CharZero

open Module

variable {F : Type*} [Field F]

theorem limitLemmaLattice_exists_scale {ι : Type*} [Fintype ι] (v : ι → LaurentSeries F)
    (hv : v ≠ 0) :
    ∃ (N : ℤ) (u : ι → PowerSeries F),
      (∀ i, HahnSeries.ofPowerSeries ℤ F (u i) = HahnSeries.single N 1 * v i) ∧
        ∃ i, PowerSeries.constantCoeff (u i) ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (funext h)
  obtain ⟨j, hj, hmin⟩ := (Finset.univ.filter fun i => v i ≠ 0).exists_min_image
    (fun i => (v i).order) ⟨i₀, by simp [hi₀]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmin
  refine ⟨-(v j).order, fun i => PowerSeries.X ^ ((v i).order - (v j).order).toNat *
    (v i).powerSeriesPart, ?_, j, ?_⟩
  · intro i
    by_cases hvi : v i = 0
    · simp [hvi]
    · have hle : (v j).order ≤ (v i).order := hmin i hvi
      rw [map_mul, HahnSeries.ofPowerSeries_X_pow, LaurentSeries.ofPowerSeries_powerSeriesPart,
        ← mul_assoc, HahnSeries.single_mul_single, mul_one]
      rw [show ((((v i).order - (v j).order).toNat : ℕ) : ℤ) + -(v i).order = -(v j).order by omega]
  · dsimp only
    rw [sub_self, Int.toNat_zero, pow_zero, one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff,
      Nat.cast_zero, add_zero]
    exact fun h => hj (HahnSeries.coeff_order_eq_zero.mp h)

def limitLemmaLattice_redSpan {Γ : Type*} (W : Submodule (LaurentSeries F) (Γ → LaurentSeries F)) :
    Submodule F (Γ → F) :=
  Submodule.span F {u | ∃ v : Γ → PowerSeries F,
    (fun γ => HahnSeries.ofPowerSeries ℤ F (v γ)) ∈ W ∧ u = fun γ => PowerSeries.constantCoeff (v γ)}

theorem limitLemmaLattice_linearIndependent {Γ ι : Type*} [Fintype ι]
    (v : ι → Γ → PowerSeries F)
    (hv : LinearIndependent F (fun i γ => PowerSeries.constantCoeff (v i γ))) :
    LinearIndependent (LaurentSeries F) (fun i γ => HahnSeries.ofPowerSeries ℤ F (v i γ)) := by
  classical
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro c hc
  by_contra hne
  have hc0 : c ≠ 0 := fun h => hne (fun i => by simp [h])
  obtain ⟨N, d, hd, i₀, hi₀⟩ := limitLemmaLattice_exists_scale c hc0
  have key : ∀ γ, ∑ i, d i * v i γ = 0 := by
    intro γ
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F)
    have h1 := congrFun hc γ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    simp only [map_sum, map_mul, hd, map_zero, mul_assoc, ← Finset.mul_sum, h1, mul_zero]
  have h2 := hv (fun i => PowerSeries.constantCoeff (d i)) (by
    funext γ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have h3 := congrArg PowerSeries.constantCoeff (key γ)
    simpa only [map_sum, map_mul, map_zero] using h3)
  exact hi₀ (h2 i₀)

theorem limitLemmaLattice_finrank_redSpan_le {Γ : Type*} [Fintype Γ]
    (W : Submodule (LaurentSeries F) (Γ → LaurentSeries F)) :
    finrank F (limitLemmaLattice_redSpan W) ≤ finrank (LaurentSeries F) W := by
  classical
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent F {u : Γ → F | ∃ v : Γ → PowerSeries F,
    (fun γ => HahnSeries.ofPowerSeries ℤ F (v γ)) ∈ W ∧ u = fun γ => PowerSeries.constantCoeff (v γ)}
  haveI : Finite b := hli.finite
  haveI : Fintype b := Fintype.ofFinite b
  have hfr : finrank F (limitLemmaLattice_redSpan W) = Fintype.card b := by
    rw [limitLemmaLattice_redSpan, ← hspan, ← finrank_span_eq_card hli, Subtype.range_coe]
  have hlift : ∀ x : b, ∃ v : Γ → PowerSeries F,
      (fun γ => HahnSeries.ofPowerSeries ℤ F (v γ)) ∈ W ∧
        (x : Γ → F) = fun γ => PowerSeries.constantCoeff (v γ) := fun x => hbs x.2
  choose V hVW hVred using hlift
  have hli' : LinearIndependent F (fun x γ => PowerSeries.constantCoeff (V x γ)) := by
    have : (fun x γ => PowerSeries.constantCoeff (V x γ)) = ((↑) : b → Γ → F) := by
      funext x; exact (hVred x).symm
    rw [this]; exact hli
  have hK := limitLemmaLattice_linearIndependent V hli'
  have hKW : LinearIndependent (LaurentSeries F) (fun x : b => (⟨_, hVW x⟩ : W)) :=
    LinearIndependent.of_comp W.subtype hK
  rw [hfr]
  exact hKW.fintype_card_le_finrank

theorem limitLemmaLattice_finrank_le_finrank_redSpan {Γ : Type*} [Fintype Γ]
    (W : Submodule (LaurentSeries F) (Γ → LaurentSeries F)) :
    finrank (LaurentSeries F) W ≤ finrank F (limitLemmaLattice_redSpan W) := by
  classical
  set U := limitLemmaLattice_redSpan W with hUdef
  let e : Γ → (Γ → F) ⧸ U := fun γ => U.mkQ (Pi.single γ 1 : Γ → F)
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' F e
  haveI : Finite κ := Finite.of_injective a ha
  haveI : Fintype κ := Fintype.ofFinite κ
  have hspan_top : Submodule.span F (Set.range e) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨x, rfl⟩ := U.mkQ_surjective q
    have hx : x = ∑ γ, x γ • (Pi.single γ 1 : Γ → F) := by
      funext γ
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum]
    refine Submodule.sum_mem _ fun γ _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩)
  have hq : finrank F ((Γ → F) ⧸ U) = Fintype.card κ := by
    rw [← finrank_top F ((Γ → F) ⧸ U), ← hspan_top, ← hspan, finrank_span_eq_card hli]
  have hcard : Fintype.card κ + finrank F U = Fintype.card Γ := by
    have h2 := Submodule.finrank_quotient_add_finrank U
    rwa [hq, Module.finrank_fintype_fun_eq_card] at h2
  let Z : Submodule (LaurentSeries F) (Γ → LaurentSeries F) :=
    Submodule.span (LaurentSeries F) (Set.range fun j : κ => (Pi.single (a j) 1 : Γ → LaurentSeries F))
  have hZli : LinearIndependent (LaurentSeries F)
      (fun j : κ => (Pi.single (a j) 1 : Γ → LaurentSeries F)) := by
    have := (Pi.basisFun (LaurentSeries F) Γ).linearIndependent.comp a ha
    simpa [Function.comp_def, Pi.basisFun_apply] using this
  have hZrank : finrank (LaurentSeries F) Z = Fintype.card κ := finrank_span_eq_card hZli
  have hZsupp : ∀ x ∈ Z, ∀ γ, γ ∉ Set.range a → x γ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      intro γ hγ
      dsimp only
      rw [Pi.single_apply, if_neg]
      rintro rfl
      exact hγ ⟨j, rfl⟩
    | zero => intro γ _; rfl
    | add y z _ _ hy hz => intro γ hγ; simp [hy γ hγ, hz γ hγ]
    | smul c y _ hy => intro γ hγ; simp [hy γ hγ]
  have hUZ : ∀ u ∈ U, (∀ γ, γ ∉ Set.range a → u γ = 0) → u = 0 := by
    intro u hu hsupp
    have hu_eq : u = ∑ j, u (a j) • (Pi.single (a j) 1 : Γ → F) := by
      funext γ
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      by_cases hγ : γ ∈ Set.range a
      · obtain ⟨j, rfl⟩ := hγ
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          rw [if_neg]
          intro h
          exact hij (ha h).symm
        · simp
      · rw [hsupp γ hγ]
        symm
        apply Finset.sum_eq_zero
        intro j _
        rw [if_neg]
        rintro rfl
        exact hγ ⟨j, rfl⟩
    have h0 : ∑ j, u (a j) • e (a j) = 0 := by
      have : ∑ j, u (a j) • e (a j) = U.mkQ (∑ j, u (a j) • (Pi.single (a j) 1 : Γ → F)) := by
        simp [e, map_sum, map_smul]
      rw [this, ← hu_eq]
      exact (Submodule.Quotient.mk_eq_zero U).mpr hu
    have hz := Fintype.linearIndependent_iff.mp hli (fun j => u (a j)) h0
    rw [hu_eq]
    simp [fun j => hz j]
  have hinf : W ⊓ Z = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxW, hxZ⟩
    rw [Submodule.mem_bot]
    by_contra hx0
    obtain ⟨N, d, hd, γ₀, hγ₀⟩ := limitLemmaLattice_exists_scale x hx0
    have hdW : (fun γ => HahnSeries.ofPowerSeries ℤ F (d γ)) ∈ W := by
      have : (fun γ => HahnSeries.ofPowerSeries ℤ F (d γ)) = HahnSeries.single N (1 : F) • x :=
        funext fun γ => by simp [hd]
      rw [this]
      exact W.smul_mem _ hxW
    have hred : (fun γ => PowerSeries.constantCoeff (d γ)) ∈ U :=
      Submodule.subset_span ⟨d, hdW, rfl⟩
    have hsupp : ∀ γ, γ ∉ Set.range a → PowerSeries.constantCoeff (d γ) = 0 := by
      intro γ hγ
      have h1 : HahnSeries.ofPowerSeries ℤ F (d γ) = HahnSeries.ofPowerSeries ℤ F 0 := by
        rw [hd, hZsupp x hxZ γ hγ, mul_zero, map_zero]
      rw [HahnSeries.ofPowerSeries_injective h1, map_zero]
    have h3 := hUZ _ hred hsupp
    exact hγ₀ (congrFun h3 γ₀)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W Z
  rw [hinf, finrank_bot, add_zero, hZrank] at hsum
  have hle : finrank (LaurentSeries F) ↥(W ⊔ Z) ≤ Fintype.card Γ :=
    (Submodule.finrank_le _).trans (by rw [Module.finrank_fintype_fun_eq_card])
  omega

theorem limitLemmaLattice_finrank_redSpan {Γ : Type*} [Fintype Γ]
    (W : Submodule (LaurentSeries F) (Γ → LaurentSeries F)) :
    finrank F (limitLemmaLattice_redSpan W) = finrank (LaurentSeries F) W :=
  le_antisymm (limitLemmaLattice_finrank_redSpan_le W) (limitLemmaLattice_finrank_le_finrank_redSpan W)

end LargeCharacteristic.CharZero

end
