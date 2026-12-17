import LargeCharacteristic.LocalInvariant.Length
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.Foundations.CoefficientFields
import LargeCharacteristic.Foundations.Substitution

noncomputable section

namespace LargeCharacteristic

open IsLocalRing MvPowerSeries

namespace LocalInvariant

private theorem rankResidueDegree_ringKrullDim_eq {m : ℕ} {k E : Type*} [Field k] [CommRing E]
    (f : MvPowerSeries (Fin m) k →+* E) (hf : f.Finite) (hinj : Function.Injective f) :
    ringKrullDim E = m := by
  letI := f.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin m) k) E := hf
  have : Algebra.IsIntegral (MvPowerSeries (Fin m) k) E := Algebra.IsIntegral.of_finite _ _
  rw [← ringKrullDim_eq_of_isIntegral hinj, ringKrullDim_mvPowerSeries, Fintype.card_fin]

private theorem rankResidueDegree_ringKrullDim_lt {m : ℕ} {k E : Type*} [Field k] [CommRing E]
    (f : MvPowerSeries (Fin m) k →+* E) (hf : f.Finite) (hker : RingHom.ker f ≠ ⊥) :
    ringKrullDim E < m := by
  have : IsDomain (MvPowerSeries (Fin m) k) := NoZeroDivisors.to_isDomain _
  have hg : (RingHom.kerLift f).Finite := by
    apply RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk (RingHom.ker f))
    have e : (RingHom.kerLift f).comp (Ideal.Quotient.mk (RingHom.ker f)) = f :=
      RingHom.ext fun x => RingHom.kerLift_mk f x
    rw [e]
    exact hf
  have heq : ringKrullDim (MvPowerSeries (Fin m) k ⧸ RingHom.ker f) = ringKrullDim E := by
    letI := (RingHom.kerLift f).toAlgebra
    have : Module.Finite (MvPowerSeries (Fin m) k ⧸ RingHom.ker f) E := hg
    have : Algebra.IsIntegral (MvPowerSeries (Fin m) k ⧸ RingHom.ker f) E :=
      Algebra.IsIntegral.of_finite _ _
    exact ringKrullDim_eq_of_isIntegral (RingHom.kerLift_injective f)
  have hdim : ringKrullDim (MvPowerSeries (Fin m) k) = m := by
    rw [ringKrullDim_mvPowerSeries, Fintype.card_fin]
  have hlt := ringKrullDim_quotient_lt (RingHom.ker f) hker
    (by rw [hdim]; exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top m))
  rw [← heq, ← hdim]
  exact hlt

private theorem rankResidueDegree_torsionFree {m : ℕ} {k k' E : Type*} [Field k] [Field k']
    [CommRing E] (β : MvPowerSeries (Fin m) k →+* E) (hβ : β.Finite)
    (htf : ∀ v d, β v * d = 0 → v = 0 ∨ d = 0) (Φ : MvPowerSeries (Fin m) k' →+* E)
    (hΦ : Φ.Finite) : ∀ v d, Φ v * d = 0 → v = 0 ∨ d = 0 := by
  intro a d had
  by_contra hne
  obtain ⟨ha, hd⟩ := not_or.mp hne
  let A : Ideal E := LinearMap.ker (LinearMap.toSpanSingleton E E d)
  have hmemA : ∀ r, r ∈ A ↔ r * d = 0 := fun r => by
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hf1 : ((Ideal.Quotient.mk A).comp β).Finite :=
    (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hβ
  have hinj1 : Function.Injective ((Ideal.Quotient.mk A).comp β) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hmemA] at hv
    exact (htf v d hv).resolve_right hd
  have hf2 : ((Ideal.Quotient.mk A).comp Φ).Finite :=
    (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hΦ
  have hker2 : RingHom.ker ((Ideal.Quotient.mk A).comp Φ) ≠ ⊥ := by
    intro h
    apply ha
    have hmem : a ∈ RingHom.ker ((Ideal.Quotient.mk A).comp Φ) := by
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hmemA]
      exact had
    rw [h] at hmem
    exact hmem
  have e1 := rankResidueDegree_ringKrullDim_eq _ hf1 hinj1
  have e2 := rankResidueDegree_ringKrullDim_lt _ hf2 hker2
  rw [e1] at e2
  exact lt_irrefl _ e2

private theorem rankResidueDegree_map_maximalIdeal {m : ℕ} {k E : Type*} [Field k] [CommRing E]
    (ψ : MvPowerSeries (Fin m) k →+* E) :
    (maximalIdeal (MvPowerSeries (Fin m) k)).map ψ = Ideal.span (Set.range fun i => ψ (X i)) := by
  rw [lengthBounds_maximalIdeal_eq_span, Ideal.map_span, ← Set.range_comp]
  rfl

private theorem rankResidueDegree_length_eq {m : ℕ} {k E : Type*} [Field k] [CommRing E]
    [IsLocalRing E] [Algebra (MvPowerSeries (Fin m) k) E]
    [IsLocalHom (algebraMap (MvPowerSeries (Fin m) k) E)] (j : ℕ) :
    Module.length (MvPowerSeries (Fin m) k)
        (E ⧸ (maximalIdeal (MvPowerSeries (Fin m) k) ^ j •
          (⊤ : Submodule (MvPowerSeries (Fin m) k) E))) =
      Module.length E (E ⧸ (Ideal.span (Set.range fun i =>
          algebraMap (MvPowerSeries (Fin m) k) E (X i))) ^ j) *
        Module.length (ResidueField (MvPowerSeries (Fin m) k)) (ResidueField E) := by
  rw [Ideal.smul_top_eq_map, Ideal.map_pow, rankResidueDegree_map_maximalIdeal,
    (Submodule.Quotient.restrictScalarsEquiv (MvPowerSeries (Fin m) k) _).length_eq]
  exact IsLocalRing.length_restrictScalars _ _ _

theorem rankResidueDegree_exists {p : ℕ} [Fact p.Prime] {D₂ : Type*} [CommRing D₂] [IsLocalRing D₂]
    [IsNoetherianRing D₂] [IsAdicComplete (maximalIdeal D₂) D₂] [CharP D₂ p]
    [CharP (ResidueField D₂) p] {κ : Type*} [Field κ] {m : ℕ}
    (β : MvPowerSeries (Fin m) κ →+* D₂) [IsLocalHom β] (hfin : β.Finite)
    (htf : ∀ v d, β v * d = 0 → v = 0 ∨ d = 0) :
    letI : Algebra κ (ResidueField D₂) := ((residue D₂).comp (β.comp MvPowerSeries.C)).toAlgebra
    ∃ φ₃ : MvPowerSeries (Fin m) (ResidueField D₂) →+* D₂,
      IsProjection D₂ φ₃ ∧ IsTorsionFreeVia D₂ φ₃ ∧ (∀ i, φ₃ (X i) = β (X i)) ∧
        Module.Finite κ (ResidueField D₂) ∧
        projectionRank D₂ φ₃ * Module.finrank κ (ResidueField D₂) =
          (letI := β.toModule; genericRank (MvPowerSeries (Fin m) κ) D₂) := by
  classical
  letI : Algebra κ (ResidueField D₂) := ((residue D₂).comp (β.comp MvPowerSeries.C)).toAlgebra
  have hXm : ∀ i, β (X i) ∈ maximalIdeal D₂ := fun i => by
    have hX : (X i : MvPowerSeries (Fin m) κ) ∈ maximalIdeal (MvPowerSeries (Fin m) κ) := by
      rw [lengthBounds_maximalIdeal_eq_span]
      exact Ideal.subset_span ⟨i, rfl⟩
    exact map_nonunit β _ hX
  obtain ⟨ι, hι⟩ := exists_coefficientField (p := p) (D := D₂)
  obtain ⟨Φ, ⟨hΦC, hΦX, hΦm⟩, -⟩ :=
    substitution_existsUnique ι (maximalIdeal D₂) (fun i => β (X i)) hXm
  have hβinj : Function.Injective β := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact (htf v 1 (by rw [hv, zero_mul])).resolve_right one_ne_zero
  have hdim : ringKrullDim D₂ = m := rankResidueDegree_ringKrullDim_eq β hfin hβinj
  have hJm : Ideal.span (Set.range fun i => β (X i)) ≤ maximalIdeal D₂ :=
    Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hXm i)
  have hrad : (Ideal.span (Set.range fun i => β (X i))).radical = maximalIdeal D₂ := by
    refine le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).mpr hJm) ?_
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P hPmem => ?_
    have hP : P.IsPrime := hPmem.2
    letI := β.toAlgebra
    have : Module.Finite (MvPowerSeries (Fin m) κ) D₂ := hfin
    have : Algebra.IsIntegral (MvPowerSeries (Fin m) κ) D₂ := Algebra.IsIntegral.of_finite _ _
    have hcomap : maximalIdeal (MvPowerSeries (Fin m) κ) =
        P.comap (algebraMap (MvPowerSeries (Fin m) κ) D₂) := by
      refine (IsLocalRing.maximalIdeal.isMaximal _).eq_of_le (Ideal.comap_ne_top _ hP.ne_top) ?_
      rw [lengthBounds_maximalIdeal_eq_span, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hPmem.1 (Ideal.subset_span ⟨i, rfl⟩)
    have hPmax : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under P
      (by
        change (P.comap (algebraMap (MvPowerSeries (Fin m) κ) D₂)).IsMaximal
        rw [← hcomap]
        exact IsLocalRing.maximalIdeal.isMaximal _)
    rw [IsLocalRing.eq_maximalIdeal hPmax]
  obtain ⟨hΦfin, hΦinj⟩ :=
    cohen_finite_injective ι hι hdim (fun i => β (X i)) hXm hrad Φ hΦC hΦX
  have hΦloc : IsLocalHom Φ := by
    refine ⟨fun y hy => ?_⟩
    by_contra hy'
    have hym : y ∈ seriesMaximalIdeal (Fin m) (ResidueField D₂) ^ 1 := by
      rw [pow_one, seriesMaximalIdeal_eq]
      exact (IsLocalRing.mem_maximalIdeal _).mpr hy'
    have h1 := hΦm 1 (Ideal.mem_map_of_mem Φ hym)
    rw [pow_one] at h1
    exact ((IsLocalRing.mem_maximalIdeal _).mp h1) hy
  have hΦCc : ∀ c, Φ (MvPowerSeries.C c) = ι c := fun c => RingHom.congr_fun hΦC c
  have hproj : IsProjection D₂ Φ :=
    ⟨hΦinj, hΦloc, fun c => by rw [hΦCc, hι], hΦfin⟩
  have htf3 : IsTorsionFreeVia D₂ Φ := rankResidueDegree_torsionFree β hfin htf Φ hΦfin
  letI algV : Algebra (MvPowerSeries (Fin m) κ) D₂ := β.toAlgebra
  letI algV₃ : Algebra (MvPowerSeries (Fin m) (ResidueField D₂)) D₂ := Φ.toAlgebra
  have hlocV : IsLocalHom (algebraMap (MvPowerSeries (Fin m) κ) D₂) := ‹IsLocalHom β›
  have hlocV₃ : IsLocalHom (algebraMap (MvPowerSeries (Fin m) (ResidueField D₂)) D₂) := hΦloc
  have finV : Module.Finite (MvPowerSeries (Fin m) κ) D₂ := hfin
  have finV₃ : Module.Finite (MvPowerSeries (Fin m) (ResidueField D₂)) D₂ := hΦfin
  have hresV₃ : Module.length (ResidueField (MvPowerSeries (Fin m) (ResidueField D₂)))
      (ResidueField D₂) = 1 := by
    have hs : Function.Surjective (algebraMap (ResidueField (MvPowerSeries (Fin m) (ResidueField D₂)))
        (ResidueField D₂)) := by
      intro y
      refine ⟨residue _ (MvPowerSeries.C y), ?_⟩
      rw [IsLocalRing.ResidueField.algebraMap_residue]
      exact hproj.residue_apply_C y
    rw [Module.length_eq_of_surjective hs]
    exact Module.length_eq_one _ _
  have hresV : Module.length (ResidueField (MvPowerSeries (Fin m) κ)) (ResidueField D₂) =
      Module.finrank (ResidueField (MvPowerSeries (Fin m) κ)) (ResidueField D₂) :=
    Module.length_eq_finrank _ _
  have hκV : Function.Bijective
      ((residue (MvPowerSeries (Fin m) κ)).comp (MvPowerSeries.C : κ →+* MvPowerSeries (Fin m) κ)) := by
    refine ⟨RingHom.injective _, fun y => ?_⟩
    obtain ⟨f, rfl⟩ := residue_surjective y
    refine ⟨constantCoeff f, ?_⟩
    rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      isUnit_iff_ne_zero, not_not]
    simp
  have hfr : Module.finrank κ (ResidueField D₂) =
      Module.finrank (ResidueField (MvPowerSeries (Fin m) κ)) (ResidueField D₂) :=
    Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective _ hκV) (RingEquiv.refl _)
      (RingHom.ext fun c => rfl)
  have hfinκ : Module.Finite κ (ResidueField D₂) :=
    Module.finite_of_finrank_pos (by rw [hfr]; exact Module.finrank_pos)
  refine ⟨Φ, hproj, htf3, hΦX, hfinκ, ?_⟩
  have hfx : (fun i => algebraMap (MvPowerSeries (Fin m) (ResidueField D₂)) D₂ (X i)) =
      fun i => algebraMap (MvPowerSeries (Fin m) κ) D₂ (X i) := funext hΦX
  have hfun : (fun j : ℕ => ((Module.length (MvPowerSeries (Fin m) κ)
        (D₂ ⧸ (maximalIdeal (MvPowerSeries (Fin m) κ) ^ j •
          (⊤ : Submodule (MvPowerSeries (Fin m) κ) D₂)))).toNat : ℝ) / (j : ℝ) ^ m) =
      fun j : ℕ => (Module.finrank (ResidueField (MvPowerSeries (Fin m) κ)) (ResidueField D₂) : ℝ) *
        (((Module.length (MvPowerSeries (Fin m) (ResidueField D₂))
          (D₂ ⧸ (maximalIdeal (MvPowerSeries (Fin m) (ResidueField D₂)) ^ j •
            (⊤ : Submodule (MvPowerSeries (Fin m) (ResidueField D₂)) D₂)))).toNat : ℝ) /
              (j : ℝ) ^ m) := by
    funext j
    rw [rankResidueDegree_length_eq, rankResidueDegree_length_eq, hresV₃, hresV, mul_one, hfx,
      ENat.toNat_mul, ENat.toNat_natCast]
    push_cast
    ring
  have hV := length_quotient_pow_tendsto (κ := κ) (n := m) D₂
  have hV₃ := (length_quotient_pow_tendsto (κ := ResidueField D₂) (n := m) D₂).const_mul
    (Module.finrank (ResidueField (MvPowerSeries (Fin m) κ)) (ResidueField D₂) : ℝ)
  rw [hfun] at hV
  have hlim := tendsto_nhds_unique hV₃ hV
  have hfact : ((m.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  rw [mul_div_assoc', div_left_inj' hfact] at hlim
  rw [hfr]
  unfold projectionRank
  rw [mul_comm]
  exact_mod_cast hlim

end LocalInvariant

end LargeCharacteristic

end
