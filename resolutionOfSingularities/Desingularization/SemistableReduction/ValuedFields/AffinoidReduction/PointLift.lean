import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SeriesEvaluation
universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.QuadraticExtensionCompletion

section
variable {Q R : Type u} [Field Q] [IsAlgClosed Q] [CommRing R] [Nontrivial R] [Algebra Q R]

open Polynomial in
theorem exists_lift_point (φ : R →+* R) (hφ : ∀ a, φ (algebraMap Q R a) = algebraMap Q R a)
    (ev₀ : R →+* Q) (hev : ∀ a, ev₀ (algebraMap Q R a) = a) (Y : R) (ρ₀ : Q) (d : ℕ) (F : ℕ → R)
    (hrel : Y ^ d + ∑ i ∈ Finset.range d, φ (F i) * Y ^ i = 0)
    (hker : ∀ g : ℕ → R, ∑ i ∈ Finset.range d, φ (g i) * Y ^ i = 0 → ∀ i < d, g i = 0)
    (hroot : ρ₀ ^ d + ∑ i ∈ Finset.range d, ev₀ (F i) * ρ₀ ^ i = 0)
    {s : ℕ} (b : Fin s → R) (hspan : ∀ f : R, ∃ c : Fin s → R, f = ∑ i, φ (c i) * b i) :
    ∃ q : R →+* Q, (∀ a, q (algebraMap Q R a) = a) ∧ (∀ c, q (φ c) = ev₀ c) ∧ q Y = ρ₀ := by
  classical
  set p₀ : R[X] := ∑ i ∈ Finset.range d, C (F i) * X ^ i with hp₀
  have hdeg : p₀.degree < d := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 fun i hi => ?_
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hi))
  set f₁ : R[X] := X ^ d + p₀ with hf₁
  have hmon : f₁.Monic := monic_X_pow_add hdeg
  have hdf : f₁.degree = d := by
    rw [hf₁, degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  set Ψ : R[X] →+* R := eval₂RingHom φ Y with hΨ
  set Φ : R[X] →+* Q := eval₂RingHom ev₀ ρ₀ with hΦ
  have hΨf : Ψ f₁ = 0 := by
    simp only [hΨ, coe_eval₂RingHom, hf₁, hp₀, eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul,
      eval₂_C]
    exact hrel
  have hΦf : Φ f₁ = 0 := by
    simp only [hΦ, coe_eval₂RingHom, hf₁, hp₀, eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul,
      eval₂_C]
    exact hroot
  have hker' : ∀ g, Ψ g = 0 → Φ g = 0 := by
    intro g hg
    have hmod := modByMonic_add_div g f₁
    set r := g %ₘ f₁ with hr_def
    have hr : Ψ r = 0 := by
      have := congrArg Ψ hmod
      rwa [map_add, map_mul, hΨf, zero_mul, add_zero, hg] at this
    have hr0 : r = 0 := by
      by_contra hne
      have hrdeg : r.natDegree < d := by
        rw [natDegree_lt_iff_degree_lt hne, ← hdf]; exact degree_modByMonic_lt g hmon
      have hsum := as_sum_range' r d hrdeg
      have h2 : ∑ i ∈ Finset.range d, φ (r.coeff i) * Y ^ i = 0 := by
        rw [hsum] at hr
        simpa only [hΨ, coe_eval₂RingHom, eval₂_finsetSum, eval₂_monomial] using hr
      have h3 := hker (fun i => r.coeff i) h2
      apply hne
      rw [hsum]
      exact Finset.sum_eq_zero fun i hi => by rw [h3 i (Finset.mem_range.1 hi), monomial_zero_right]
    rw [← hmod, hr0, zero_add, map_mul, hΦf, zero_mul]
  set B := Ψ.range with hB
  let e := RingHom.quotientKerEquivRange Ψ
  let φB : B →+* Q := (Ideal.Quotient.lift (RingHom.ker Ψ) Φ (fun g hg => hker' g hg)).comp
    e.symm.toRingHom
  have hφB : ∀ g, φB (Ψ.rangeRestrict g) = Φ g := by
    intro g
    have : e.symm (Ψ.rangeRestrict g) = Ideal.Quotient.mk _ g := by
      rw [RingEquiv.symm_apply_eq]; rfl
    simp only [φB, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, this, Ideal.Quotient.lift_mk]
  have hmemB : ∀ c, φ c ∈ B := fun c => ⟨C c, by simp [hΨ]⟩
  have hφBφ : ∀ c, φB ⟨φ c, hmemB c⟩ = ev₀ c := by
    intro c
    have : (⟨φ c, hmemB c⟩ : B) = Ψ.rangeRestrict (C c) := Subtype.ext (by simp [hΨ])
    rw [this, hφB]; simp [hΦ]
  have hcB : ∀ a : Q, algebraMap Q R a ∈ B := fun a => by rw [← hφ]; exact hmemB _
  have hφBc : ∀ a : Q, φB ⟨algebraMap Q R a, hcB a⟩ = a := by
    intro a
    have : (⟨algebraMap Q R a, hcB a⟩ : B) = ⟨φ (algebraMap Q R a), hmemB _⟩ :=
      Subtype.ext (hφ a).symm
    rw [this, hφBφ, hev]
  let _ : Algebra B R := B.subtype.toAlgebra
  have halg : ∀ x : B, algebraMap B R x = x := fun _ => rfl
  have hfin : Module.Finite B R := by
    refine ⟨⟨Finset.univ.image b, eq_top_iff.2 fun f _ => ?_⟩⟩
    obtain ⟨c, rfl⟩ := hspan f
    refine Submodule.sum_mem _ fun i _ => ?_
    have : φ (c i) * b i = (⟨φ (c i), hmemB _⟩ : B) • b i := by rw [Algebra.smul_def]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have : Algebra.IsIntegral B R := Algebra.IsIntegral.of_finite B R
  have hsurj : Function.Surjective φB := fun a => ⟨_, hφBc a⟩
  have hmax : (RingHom.ker φB).IsMaximal := RingHom.ker_isMaximal_of_surjective φB hsurj
  have hbot : RingHom.ker (algebraMap B R) ≤ RingHom.ker φB := by
    intro x hx
    rw [RingHom.mem_ker, halg] at hx
    have : x = 0 := Subtype.ext hx
    rw [RingHom.mem_ker, this, map_zero]
  obtain ⟨P, hPmax, hP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (RingHom.ker φB) hbot
  let _ := Ideal.Quotient.field P
  set π := Ideal.Quotient.mk P with hπ
  set g : Q →+* R ⧸ P := π.comp (algebraMap Q R) with hg
  have hbπ : ∀ x : B, π (x : R) = g (φB x) := by
    intro x
    have hx : x - ⟨algebraMap Q R (φB x), hcB _⟩ ∈ RingHom.ker φB := by
      rw [RingHom.mem_ker, map_sub, hφBc, sub_self]
    rw [← hP, Ideal.mem_comap, map_sub, halg, halg] at hx
    exact Ideal.Quotient.eq.2 hx
  have hint : g.IsIntegral := by
    intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, hpm, hp⟩ := Algebra.IsIntegral.isIntegral (R := B) f
    refine ⟨p.map φB, hpm.map φB, ?_⟩
    rw [eval₂_map]
    have : g.comp φB = π.comp (algebraMap B R) := RingHom.ext fun x => (hbπ x).symm
    rw [this, ← hom_eval₂]
    have hp' : eval₂ (algebraMap B R) f p = 0 := hp
    rw [hp', map_zero]
  have hbij := IsAlgClosed.ringHom_bijective_of_isIntegral g hint
  let eg := RingEquiv.ofBijective g hbij
  have heg : ∀ a, eg.symm (g a) = a := fun a => eg.symm_apply_apply a
  refine ⟨eg.symm.toRingHom.comp π, fun a => heg a, fun c => ?_, ?_⟩
  · have := hbπ ⟨φ c, hmemB c⟩
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom]
    rw [this, heg, hφBφ]
  · have hY : Y ∈ B := ⟨X, by simp [hΨ]⟩
    have := hbπ ⟨Y, hY⟩
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom]
    rw [this, heg]
    have : (⟨Y, hY⟩ : B) = Ψ.rangeRestrict X := Subtype.ext (by simp [hΨ])
    rw [this, hφB]; simp [hΦ]

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.QuadraticExtensionCompletion
