import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.WeightZeroChartGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.MonomialChartDifferentials
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.WeightZeroDescent
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart Desingularization.LogResolution.Torification Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.TorificChartMonoid
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_of_generators_mem_differentialMemSubring {A : Subalgebra k K} (I : Ideal A) (N : Submodule (A ⧸ I) (Ω[(A ⧸ I)⁄ℤ])) (S : Set K)
    (hSA : S ⊆ A) (hAS : A ≤ Algebra.adjoin k S) (hS : ∀ y (h : y ∈ S), (⟨y, hSA h⟩ : A) ∈ TorificChartMonoid.differentialMemSubring I N)
    (hk : ∀ a : k, algebraMap k A a ∈ TorificChartMonoid.differentialMemSubring I N) : ∀ ω : Ω[(A ⧸ I)⁄ℤ], ω ∈ N := by
  have hle : Algebra.adjoin k S ≤ A := Algebra.adjoin_le hSA
  have hall : ∀ y (hy : y ∈ Algebra.adjoin k S), (⟨y, hle hy⟩ : A) ∈ TorificChartMonoid.differentialMemSubring I N := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy => exact hS y hy
    | algebraMap a => exact TorificChartMonoid.mem_subring_of_coe_eq (TorificChartMonoid.differentialMemSubring I N) rfl (hk a)
    | add y z hy hz ihy ihz => exact TorificChartMonoid.mk_add_mem_subring (TorificChartMonoid.differentialMemSubring I N) (hle hy) (hle hz) _ ihy ihz
    | mul y z hy hz ihy ihz => exact TorificChartMonoid.mk_mul_mem_subring (TorificChartMonoid.differentialMemSubring I N) (hle hy) (hle hz) _ ihy ihz
  intro ω
  have hsp : ω ∈ Submodule.span (A ⧸ I) (Set.range (KaehlerDifferential.D ℤ (A ⧸ I))) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine (Submodule.span_le.2 ?_) hsp
  rintro _ ⟨z, rfl⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact TorificChartMonoid.mem_subring_of_coe_eq (TorificChartMonoid.differentialMemSubring I N) rfl (hall a.1 (hAS a.2))
end

theorem forall_map_mem_differentialMemSubring {A E0 : Type u} [CommRing A] [CommRing E0] (I : Ideal A) (N : Submodule (A ⧸ I) (Ω[(A ⧸ I)⁄ℤ]))
    (ι : E0 →+* A) (J : Ideal E0) (hJ : ∀ a ∈ J, ((Ideal.Quotient.mk I).comp ι) a = 0) {M : Type u} (gen : M → E0)
    (hU : ∀ ω : Ω[(E0 ⧸ J)⁄ℤ], ω ∈ Submodule.span (E0 ⧸ J)
      (Set.range fun i => KaehlerDifferential.D ℤ (E0 ⧸ J) (Ideal.Quotient.mk J (gen i))))
    (hgen : ∀ i, ι (gen i) ∈ TorificChartMonoid.differentialMemSubring I N) : ∀ e, ι e ∈ TorificChartMonoid.differentialMemSubring I N := by
  let φ : E0 ⧸ J →+* A ⧸ I := Ideal.Quotient.lift J ((Ideal.Quotient.mk I).comp ι) hJ
  have hφ : ∀ e, φ (Ideal.Quotient.mk J e) = Ideal.Quotient.mk I (ι e) := fun e => Ideal.Quotient.lift_mk _ _ _
  letI : Module (E0 ⧸ J) ((Ω[(A ⧸ I)⁄ℤ]) ⧸ N) := Module.compHom _ φ
  let Dl : (E0 ⧸ J) →ₗ[ℤ] (Ω[(A ⧸ I)⁄ℤ]) ⧸ N :=
    (N.mkQ.restrictScalars ℤ).comp ((KaehlerDifferential.D ℤ (A ⧸ I)).toLinearMap.comp φ.toIntAlgHom.toLinearMap)
  have hDl : ∀ a, Dl a = N.mkQ (KaehlerDifferential.D ℤ (A ⧸ I) (φ a)) := fun _ => rfl
  let D' : Derivation ℤ (E0 ⧸ J) ((Ω[(A ⧸ I)⁄ℤ]) ⧸ N) :=
    Derivation.mk' Dl (fun a b => by
      rw [hDl, hDl, hDl, map_mul, Derivation.leibniz, map_add, map_smul, map_smul]
      rfl)
  have hD' : ∀ a, D' a = N.mkQ (KaehlerDifferential.D ℤ (A ⧸ I) (φ a)) := fun _ => rfl
  intro e
  have hw := hU (KaehlerDifferential.D ℤ _ (Ideal.Quotient.mk J e))
  have hL := Submodule.mem_map_of_mem (f := D'.liftKaehlerDifferential) hw
  rw [Submodule.map_span, Derivation.liftKaehlerDifferential_comp_D, hD', hφ] at hL
  have hz : D'.liftKaehlerDifferential '' Set.range (fun i => KaehlerDifferential.D ℤ (E0 ⧸ J)
      (Ideal.Quotient.mk J (gen i))) ⊆ {0} := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff, Derivation.liftKaehlerDifferential_comp_D, hD', hφ, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact hgen i
  have h0 := Submodule.span_mono (R := E0 ⧸ J) hz hL
  rw [Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at h0
  exact h0

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K''] [FaithfulSMul k K'']
variable {p : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : HomogeneousChartData (K' := K') p T E r f)
  (g : Fin r → ExponentLattice H.s H.cc)
variable {r₀ f₀ : ℕ} (ψ : H.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f₀ → ℤ)) (Q₀ : AddSubmonoid (Fin r₀ → ℤ))

theorem exists_mem_comapBase_algebraMap_eq_residueGenerators (j : Fin H.ny2) : ∃ z : K', z ∈ comapBase (K := K') E ∧ algebraMap K' K'' z = H.y'' j := by
  obtain ⟨-, hM, -⟩ := H.differentialsSpanned
  obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 (hM (Or.inr ⟨j, rfl⟩))
  exact ⟨z, hz, hzy⟩

noncomputable def residueGenerator (j : Fin H.ny2) : K' := Classical.choose (exists_mem_comapBase_algebraMap_eq_residueGenerators H j)

theorem residueGenerator_mem_comapBase (j : Fin H.ny2) : residueGenerator H j ∈ comapBase (K := K') E := (Classical.choose_spec (exists_mem_comapBase_algebraMap_eq_residueGenerators H j)).1

theorem algebraMap_residueGenerator (j : Fin H.ny2) : algebraMap K' K'' (residueGenerator H j) = H.y'' j := (Classical.choose_spec (exists_mem_comapBase_algebraMap_eq_residueGenerators H j)).2

theorem kaehlerDifferential_quotient_mem_span_chart (hT : Transcendental K' T) (hinv : IsWeightInvariant (K' := K') T E) (hmem : KernelChartMonoidSplits H g ψ Q₀) (x : K')
    (hxA : x ∈ comapBase (K := K') (monomialChart H g)) (hfx : f / x ∈ comapBase (K := K') (monomialChart H g)) (hx0 : x ≠ 0)
    (hQA : ∀ q ∈ Q₀, unitMonomial (chartUnit H ψ) q ∈ comapBase (K := K') (monomialChart H g))
    (hyA : ∀ i, Fin.append (chartParameter H ψ) (residueGenerator H) i ∈ comapBase (K := K') (monomialChart H g)) :
    ∀ ω : Ω[(comapBase (K := K') (monomialChart H g) ⧸ Ideal.span {(⟨x, hxA⟩ : comapBase (K := K') (monomialChart H g))})⁄ℤ],
      ω ∈ Submodule.span (comapBase (K := K') (monomialChart H g) ⧸ Ideal.span {(⟨x, hxA⟩ : comapBase (K := K') (monomialChart H g))})
        ({ω' | ∃ (q : Fin r₀ → ℤ) (hq : q ∈ Q₀), ω' = KaehlerDifferential.D ℤ
            (comapBase (K := K') (monomialChart H g) ⧸ Ideal.span {(⟨x, hxA⟩ : comapBase (K := K') (monomialChart H g))})
            (Ideal.Quotient.mk _ ⟨unitMonomial (chartUnit H ψ) q, hQA q hq⟩)} ∪
          Set.range fun j => KaehlerDifferential.D ℤ
            (comapBase (K := K') (monomialChart H g) ⧸ Ideal.span {(⟨x, hxA⟩ : comapBase (K := K') (monomialChart H g))})
            (Ideal.Quotient.mk _ ⟨Fin.append (chartParameter H ψ) (residueGenerator H) j, hyA j⟩)) := by
  classical
  set I : Ideal (comapBase (K := K') (monomialChart H g)) := Ideal.span {(⟨x, hxA⟩ : comapBase (K := K') (monomialChart H g))} with hIdef
  set N : Submodule (comapBase (K := K') (monomialChart H g) ⧸ I) (Ω[(comapBase (K := K') (monomialChart H g) ⧸ I)⁄ℤ]) :=
    Submodule.span (comapBase (K := K') (monomialChart H g) ⧸ I)
        ({ω' | ∃ (q : Fin r₀ → ℤ) (hq : q ∈ Q₀), ω' = KaehlerDifferential.D ℤ (comapBase (K := K') (monomialChart H g) ⧸ I)
            (Ideal.Quotient.mk _ ⟨unitMonomial (chartUnit H ψ) q, hQA q hq⟩)} ∪
          Set.range fun j => KaehlerDifferential.D ℤ (comapBase (K := K') (monomialChart H g) ⧸ I)
            (Ideal.Quotient.mk _ ⟨Fin.append (chartParameter H ψ) (residueGenerator H) j, hyA j⟩)) with hNdef
  have hgenQ : ∀ q (hq : q ∈ Q₀), (⟨unitMonomial (chartUnit H ψ) q, hQA q hq⟩ : comapBase (K := K') (monomialChart H g)) ∈ TorificChartMonoid.differentialMemSubring I N :=
    fun q hq => Submodule.subset_span (Or.inl ⟨q, hq, rfl⟩)
  have hgenY : ∀ j, (⟨Fin.append (chartParameter H ψ) (residueGenerator H) j, hyA j⟩ : comapBase (K := K') (monomialChart H g)) ∈ TorificChartMonoid.differentialMemSubring I N :=
    fun j => Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  have hchi : ∀ z : H.wt.ker, (z : ExponentLattice H.s H.cc) ∈ torificChartMonoid (positiveOrthant H.s) H.wt g →
      ∀ h : weightZeroCharacter H z ∈ comapBase (K := K') (monomialChart H g), (⟨weightZeroCharacter H z, h⟩ : comapBase (K := K') (monomialChart H g)) ∈ TorificChartMonoid.differentialMemSubring I N := by
    intro z hz h
    obtain ⟨h1, h2⟩ := (hmem z).1 hz
    have e1 : (⟨weightZeroCharacter H z, h⟩ : comapBase (K := K') (monomialChart H g)) = ⟨unitMonomial (chartUnit H ψ) (ψ z).1, hQA _ h1⟩ *
        ∏ j, (⟨Fin.append (chartParameter H ψ) (residueGenerator H) (Fin.castAdd H.ny2 j), hyA _⟩ : comapBase (K := K') (monomialChart H g)) ^
          ((ψ z).2 j).toNat := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, Fin.append_left]
      rw [unitMonomial_chartUnit, weightZeroCharacter_eq_fst_mul_snd H ψ z, weightZeroCharacter_symm_snd_eq_prod H ψ _ h2]
    rw [e1]
    exact (TorificChartMonoid.differentialMemSubring I N).mul_mem (hgenQ _ h1) ((TorificChartMonoid.differentialMemSubring I N).prod_mem fun j _ => (TorificChartMonoid.differentialMemSubring I N).pow_mem (hgenY _) _)
  obtain ⟨hfE0, hM, hU⟩ := H.differentialsSpanned
  let eqv := Subalgebra.equivMapOfInjective (comapBase (K := K') E) (IsScalarTower.toAlgHom k K' K'')
    (algebraMap K' K'').injective
  let ι : weightZeroPart (K' := K') E →+* comapBase (K := K') (monomialChart H g) :=
    ((Subalgebra.inclusion (comapBase_le_comapBase_monomialChart H g hinv)).comp eqv.symm.toAlgHom).toRingHom
  have hι : ∀ e : weightZeroPart (K' := K') E, algebraMap K' K'' (ι e : K') = e := by
    intro e
    have h1 : ((eqv (eqv.symm e) : _) : K'') = IsScalarTower.toAlgHom k K' K'' (eqv.symm e : K') :=
      Subalgebra.coe_equivMapOfInjective_apply _ _ _ _
    have h2 : ((eqv (eqv.symm e) : _) : K'') = (e : K'') := congrArg Subtype.val (eqv.apply_symm_apply e)
    exact h1.symm.trans h2
  have hιeq : ∀ (e : weightZeroPart (K' := K') E) (a : comapBase (K := K') (monomialChart H g)), algebraMap K' K'' (a : K') = e → ι e = a :=
    fun e a h => Subtype.ext ((algebraMap K' K'').injective ((hι e).trans h.symm))
  have hE0 : ∀ e : weightZeroPart (K' := K') E, ι e ∈ TorificChartMonoid.differentialMemSubring I N := by
    refine forall_map_mem_differentialMemSubring I N ι _ ?_ (fun y : ↑(H.χ '' {a | a ∈ extendedMonoid (positiveOrthant H.s) H.cc ∧ H.wt a = 0} ∪ Set.range H.y'') =>
      (⟨y.1, hM y.2⟩ : weightZeroPart (K' := K') E)) hU ?_
    · intro a ha
      rw [← RingHom.mem_ker]
      revert a
      rw [← SetLike.le_def, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
      have e2 : ι ⟨algebraMap K' K'' f, hfE0⟩ = ⟨f / x, hfx⟩ * ⟨x, hxA⟩ := by
        refine hιeq _ _ ?_
        rw [MulMemClass.coe_mul]
        rw [div_mul_cancel₀ _ hx0]
      rw [RingHom.comp_apply, e2, Ideal.Quotient.eq_zero_iff_mem]
      exact I.mul_mem_left _ (Ideal.subset_span rfl)
    · rintro ⟨y, hy⟩
      rcases hy with ⟨a, ⟨ha, hwa⟩, rfl⟩ | ⟨j, rfl⟩
      · have := hchi ⟨a, hwa⟩ (WeightIdeal.mem_torificChartMonoid_of_mem_extendedMonoid H ha) (weightZeroCharacter_mem_comapBase H g (WeightIdeal.mem_torificChartMonoid_of_mem_extendedMonoid H ha))
        rwa [hιeq _ ⟨weightZeroCharacter H ⟨a, hwa⟩, weightZeroCharacter_mem_comapBase H g (WeightIdeal.mem_torificChartMonoid_of_mem_extendedMonoid H ha)⟩ (algebraMap_weightZeroCharacter H _)]
      · have := hgenY (Fin.natAdd f₀ j)
        rwa [hιeq _ ⟨Fin.append (chartParameter H ψ) (residueGenerator H) (Fin.natAdd f₀ j), hyA _⟩ (by show algebraMap K' K'' (Fin.append (chartParameter H ψ) (residueGenerator H) (Fin.natAdd f₀ j)) = H.y'' j; rw [Fin.append_right, algebraMap_residueGenerator])]
  refine mem_of_generators_mem_differentialMemSubring I N (weightZeroChartGenerators H g) ?_ (comapBase_monomialChart_le_adjoin H g hT) ?_ ?_
  · rintro _ (hx | ⟨y, hy, rfl⟩)
    · exact comapBase_le_comapBase_monomialChart H g hinv hx
    · exact weightZeroCharacter_mem_comapBase H g hy
  · rintro y (hy | ⟨z, hz, rfl⟩)
    · have := hE0 ⟨algebraMap K' K'' y, ⟨y, hy, rfl⟩⟩
      rwa [hιeq _ ⟨y, comapBase_le_comapBase_monomialChart H g hinv hy⟩ rfl] at this
    · exact hchi z hz _
  · intro a
    have := hE0 ⟨algebraMap k K'' a, (weightZeroPart (K' := K') E).algebraMap_mem a⟩
    rwa [hιeq _ (algebraMap k _ a) (by show algebraMap K' K'' (algebraMap k K' a) = algebraMap k K'' a; rw [← IsScalarTower.algebraMap_apply])] at this
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.WeightZeroDescent
