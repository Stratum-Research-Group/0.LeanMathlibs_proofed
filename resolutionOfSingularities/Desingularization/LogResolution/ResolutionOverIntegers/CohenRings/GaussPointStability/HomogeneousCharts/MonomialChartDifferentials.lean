import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.PolynomialToChartHom
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.TorificChartMonoid
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart Desingularization.LogResolution.Torification
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K''] [FaithfulSMul k K'']
variable {p : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : HomogeneousChartData (K' := K') p T E r f)
variable {r' f' : ℕ} (ψ : ExponentLattice H.s H.cc ≃+ (Fin r' → ℤ) × (Fin f' → ℤ)) (Q'' : AddSubmonoid (Fin r' → ℤ))
  (g : Fin r → ExponentLattice H.s H.cc)

theorem character_symm_mem_adjoin {F : Set K''} (G : Set (Fin r' → ℤ)) (hG : AddSubmonoid.closure G = Q'')
    (hF : ∀ q ∈ G, H.χ (ψ.symm (q, 0)) ∈ F) {q : Fin r' → ℤ} (hq : q ∈ Q'') :
    H.χ (ψ.symm (q, 0)) ∈ Algebra.adjoin k F := by
  rw [← hG] at hq
  induction hq using AddSubmonoid.closure_induction with
  | mem q hq => exact Algebra.subset_adjoin (hF q hq)
  | zero => rw [Prod.mk_zero_zero, map_zero, H.χ_zero]; exact Subalgebra.one_mem _
  | add a b _ _ ha hb =>
    have e : ((a + b, (0 : Fin f' → ℤ)) : (Fin r' → ℤ) × (Fin f' → ℤ)) = (a, 0) + (b, 0) := by simp
    rw [e, map_add, H.χ_add]; exact Subalgebra.mul_mem _ ha hb

theorem monomialChart_fg (hE0 : (weightZeroPart (K' := K') E).FG) (hQfg : Q''.FG) (hmem : TorificMonoidEqProdNat H ψ Q'' g) :
    (monomialChart H g).FG := by
  classical
  obtain ⟨G, hG, -⟩ := hQfg.exists_minimal_closure_eq
  obtain ⟨sE, hsE⟩ := hE0
  set F : Set K'' := (fun q => H.χ (ψ.symm (q, 0))) '' (G : Set (Fin r' → ℤ)) ∪ Set.range (chartParameter H ψ) with hF
  have hQt : ∀ x ∈ torificChartMonoid (positiveOrthant H.s) H.wt g, H.χ x ∈ Algebra.adjoin k F := by
    intro x hx
    obtain ⟨h1, h2⟩ := (hmem x).1 hx
    rw [character_eq_mul_fst_snd H ψ x, character_symm_zero_eq_prod_chartParameter_pow H ψ _ h2]
    refine Subalgebra.mul_mem _ (character_symm_mem_adjoin H ψ Q'' (G : Set (Fin r' → ℤ)) hG
      (fun q hq => Or.inl ⟨q, hq, rfl⟩) h1) ?_
    apply prod_mem; intro j _; apply pow_mem; apply Algebra.subset_adjoin; exact Or.inr ⟨j, rfl⟩
  have hFfin : F.Finite := by
    refine Set.Finite.union (Set.Finite.image _ G.finite_toSet) (Set.finite_range _)
  have hfin : ((sE : Set K'') ∪ F).Finite := Set.Finite.union sE.finite_toSet hFfin
  refine Subalgebra.fg_def.2 ⟨_, hfin, ?_⟩
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x (hx | (⟨q, hq, rfl⟩ | ⟨j, rfl⟩))
    · refine Algebra.subset_adjoin (Or.inl ?_)
      rw [← hsE]; exact Algebra.subset_adjoin hx
    · exact character_mem_monomialChart H g (symm_fst_mem_torificChartMonoid H ψ Q'' g hmem (hG ▸ AddSubmonoid.subset_closure hq))
    · exact character_mem_monomialChart H g (symm_single_mem_torificChartMonoid H ψ Q'' g hmem j)
  · apply Algebra.adjoin_le
    rintro x (hx | ⟨y, hy, rfl⟩)
    · have : x ∈ Algebra.adjoin k (sE : Set K'') := by rw [hsE]; exact hx
      exact Algebra.adjoin_mono Set.subset_union_left this
    · exact Algebra.adjoin_mono Set.subset_union_right (hQt y hy)

theorem isFractionField_monomialChart {c : K'} (hT : InvariantChartSetting p T E r c f) : IsFractionField (monomialChart H g) := by
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hT.chart.2.1 x
  exact ⟨a, WeightIdeal.le_monomialChart H hT.inv g ha, b, WeightIdeal.le_monomialChart H hT.inv g hb, hb0, rfl⟩

theorem mem_subring_of_coe_eq {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A : Subalgebra k K} (S : Subring A) {a b : A}
    (h : (a : K) = b) (ha : a ∈ S) : b ∈ S := (Subtype.ext h : a = b) ▸ ha

theorem mk_add_mem_subring {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A : Subalgebra k K} (S : Subring A) {y z : K}
    (hy : y ∈ A) (hz : z ∈ A) (h : y + z ∈ A) (ha : (⟨y, hy⟩ : A) ∈ S) (hb : (⟨z, hz⟩ : A) ∈ S) : (⟨y + z, h⟩ : A) ∈ S :=
  S.add_mem ha hb

theorem mk_mul_mem_subring {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A : Subalgebra k K} (S : Subring A) {y z : K}
    (hy : y ∈ A) (hz : z ∈ A) (h : y * z ∈ A) (ha : (⟨y, hy⟩ : A) ∈ S) (hb : (⟨z, hz⟩ : A) ∈ S) : (⟨y * z, h⟩ : A) ∈ S :=
  S.mul_mem ha hb

def differentialMemSubring {A : Type u} [CommRing A] (I : Ideal A) (N : Submodule (A ⧸ I) (Ω[(A ⧸ I)⁄ℤ])) : Subring A where
  carrier := {a | KaehlerDifferential.D ℤ (A ⧸ I) (Ideal.Quotient.mk I a) ∈ N}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_mul, Derivation.leibniz] at *
    exact N.add_mem (N.smul_mem _ hb) (N.smul_mem _ ha)
  one_mem' := by simp
  add_mem' {a b} ha hb := by simp only [Set.mem_setOf_eq, map_add] at *; exact N.add_mem ha hb
  zero_mem' := by simp
  neg_mem' {a} ha := by simp only [Set.mem_setOf_eq, map_neg] at *; exact N.neg_mem ha

theorem kaehlerDifferential_quotient_mem_span_D_generators {c : K'} (hT : InvariantChartSetting p T E r c f) (hmem : TorificMonoidEqProdNat H ψ Q'' g) (x : K'') (hxA : x ∈ monomialChart H g)
    (hfx : algebraMap K' K'' f / x ∈ monomialChart H g) (hx0 : x ≠ 0)
    (hQA : ∀ q ∈ Q'', unitMonomial (chartUnit H ψ) q ∈ monomialChart H g)
    (hyA : ∀ i, Fin.append (chartParameter H ψ) H.y'' i ∈ monomialChart H g) :
    ∀ ω : Ω[(monomialChart H g ⧸ Ideal.span {(⟨x, hxA⟩ : monomialChart H g)})⁄ℤ],
      ω ∈ Submodule.span (monomialChart H g ⧸ Ideal.span {(⟨x, hxA⟩ : monomialChart H g)})
        ({ω' | ∃ (q : Fin r' → ℤ) (hq : q ∈ Q''), ω' = KaehlerDifferential.D ℤ
            (monomialChart H g ⧸ Ideal.span {(⟨x, hxA⟩ : monomialChart H g)}) (Ideal.Quotient.mk _ ⟨unitMonomial (chartUnit H ψ) q, hQA q hq⟩)} ∪
          Set.range fun j => KaehlerDifferential.D ℤ (monomialChart H g ⧸ Ideal.span {(⟨x, hxA⟩ : monomialChart H g)})
            (Ideal.Quotient.mk _ ⟨Fin.append (chartParameter H ψ) H.y'' j, hyA j⟩)) := by
  classical
  set I : Ideal (monomialChart H g) := Ideal.span {(⟨x, hxA⟩ : monomialChart H g)} with hIdef
  set N : Submodule (monomialChart H g ⧸ I) (Ω[(monomialChart H g ⧸ I)⁄ℤ]) := Submodule.span (monomialChart H g ⧸ I)
        ({ω' | ∃ (q : Fin r' → ℤ) (hq : q ∈ Q''), ω' = KaehlerDifferential.D ℤ (monomialChart H g ⧸ I)
            (Ideal.Quotient.mk _ ⟨unitMonomial (chartUnit H ψ) q, hQA q hq⟩)} ∪
          Set.range fun j => KaehlerDifferential.D ℤ (monomialChart H g ⧸ I)
            (Ideal.Quotient.mk _ ⟨Fin.append (chartParameter H ψ) H.y'' j, hyA j⟩)) with hNdef
  have hgenQ : ∀ q (hq : q ∈ Q''), (⟨unitMonomial (chartUnit H ψ) q, hQA q hq⟩ : monomialChart H g) ∈ differentialMemSubring I N :=
    fun q hq => Submodule.subset_span (Or.inl ⟨q, hq, rfl⟩)
  have hgenY : ∀ j, (⟨Fin.append (chartParameter H ψ) H.y'' j, hyA j⟩ : monomialChart H g) ∈ differentialMemSubring I N :=
    fun j => Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  have hchi : ∀ z ∈ torificChartMonoid (positiveOrthant H.s) H.wt g, ∀ h : H.χ z ∈ monomialChart H g, (⟨H.χ z, h⟩ : monomialChart H g) ∈ differentialMemSubring I N := by
    intro z hz h
    obtain ⟨h1, h2⟩ := (hmem z).1 hz
    have e1 : (⟨H.χ z, h⟩ : monomialChart H g) = ⟨unitMonomial (chartUnit H ψ) (ψ z).1, hQA _ h1⟩ *
        ∏ j, (⟨Fin.append (chartParameter H ψ) H.y'' (Fin.castAdd H.ny2 j), hyA _⟩ : monomialChart H g) ^ ((ψ z).2 j).toNat := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, Fin.append_left]
      rw [unitMonomial_chartUnit, character_eq_mul_fst_snd H ψ z, character_symm_zero_eq_prod_chartParameter_pow H ψ _ h2]
    rw [e1]
    exact (differentialMemSubring I N).mul_mem (hgenQ _ h1) ((differentialMemSubring I N).prod_mem fun j _ => (differentialMemSubring I N).pow_mem (hgenY _) _)
  have hE0A : weightZeroPart (K' := K') E ≤ monomialChart H g := (WeightIdeal.weightZeroPart_le E).trans (WeightIdeal.le_monomialChart H hT.inv g)
  obtain ⟨hfE0, hM, hU⟩ := H.differentialsSpanned
  set J : Ideal (weightZeroPart (K' := K') E) := Ideal.span {(⟨algebraMap K' K'' f, hfE0⟩ : weightZeroPart (K' := K') E)} with hJdef
  let ι : weightZeroPart (K' := K') E →+* monomialChart H g := (Subalgebra.inclusion hE0A).toRingHom
  have hι : ∀ e : weightZeroPart (K' := K') E, ((ι e : monomialChart H g) : K'') = e := fun _ => rfl
  have hJ : ∀ a ∈ J, ((Ideal.Quotient.mk I).comp ι) a = 0 := by
    intro a ha
    rw [← RingHom.mem_ker]
    revert a
    rw [← SetLike.le_def, hJdef, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    have e2 : ι ⟨algebraMap K' K'' f, hfE0⟩ = ⟨algebraMap K' K'' f / x, hfx⟩ * ⟨x, hxA⟩ := by
      apply Subtype.ext; rw [hι, MulMemClass.coe_mul]; field_simp
    rw [RingHom.comp_apply, e2, Ideal.Quotient.eq_zero_iff_mem]
    exact I.mul_mem_left _ (Ideal.subset_span rfl)
  let φ : weightZeroPart (K' := K') E ⧸ J →+* monomialChart H g ⧸ I := Ideal.Quotient.lift J ((Ideal.Quotient.mk I).comp ι) hJ
  have hφ : ∀ e, φ (Ideal.Quotient.mk J e) = Ideal.Quotient.mk I (ι e) := fun e => Ideal.Quotient.lift_mk _ _ _
  letI : Module (weightZeroPart (K' := K') E ⧸ J) ((Ω[(monomialChart H g ⧸ I)⁄ℤ]) ⧸ N) := Module.compHom _ φ
  let Dl : (weightZeroPart (K' := K') E ⧸ J) →ₗ[ℤ] (Ω[(monomialChart H g ⧸ I)⁄ℤ]) ⧸ N :=
    (N.mkQ.restrictScalars ℤ).comp ((KaehlerDifferential.D ℤ (monomialChart H g ⧸ I)).toLinearMap.comp
      φ.toIntAlgHom.toLinearMap)
  have hDl : ∀ a, Dl a = N.mkQ (KaehlerDifferential.D ℤ (monomialChart H g ⧸ I) (φ a)) := fun _ => rfl
  let D' : Derivation ℤ (weightZeroPart (K' := K') E ⧸ J) ((Ω[(monomialChart H g ⧸ I)⁄ℤ]) ⧸ N) :=
    Derivation.mk' Dl (fun a b => by
      rw [hDl, hDl, hDl, map_mul, Derivation.leibniz, map_add, map_smul, map_smul]
      rfl)
  have hD' : ∀ a, D' a = N.mkQ (KaehlerDifferential.D ℤ (monomialChart H g ⧸ I) (φ a)) := fun _ => rfl
  have hE0 : ∀ e : weightZeroPart (K' := K') E, ι e ∈ differentialMemSubring I N := by
    intro e
    have hw := hU (KaehlerDifferential.D ℤ _ (Ideal.Quotient.mk J e))
    have hL := Submodule.mem_map_of_mem (f := D'.liftKaehlerDifferential) hw
    rw [Submodule.map_span, Derivation.liftKaehlerDifferential_comp_D, hD', hφ] at hL
    have hz : D'.liftKaehlerDifferential '' Set.range (fun y : ↑(H.χ '' {a | a ∈ extendedMonoid (positiveOrthant H.s) H.cc ∧ H.wt a = 0} ∪
        Set.range H.y'') => KaehlerDifferential.D ℤ (weightZeroPart (K' := K') E ⧸ J)
          (Ideal.Quotient.mk J ⟨y.1, hM y.2⟩)) ⊆ {0} := by
      rintro _ ⟨_, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
      rw [Set.mem_singleton_iff, Derivation.liftKaehlerDifferential_comp_D, hD', hφ, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      rcases hy with ⟨z, ⟨hz1, -⟩, rfl⟩ | ⟨j, rfl⟩
      · exact hchi z (WeightIdeal.mem_torificChartMonoid_of_mem_extendedMonoid H hz1) _
      · have e3 : ι ⟨H.y'' j, hM (Or.inr ⟨j, rfl⟩)⟩ = ⟨Fin.append (chartParameter H ψ) H.y'' (Fin.natAdd f' j), hyA _⟩ := by
          apply Subtype.ext; exact (Fin.append_right _ _ _).symm
        rw [e3]; exact hgenY _
    have h0 := Submodule.span_mono (R := weightZeroPart (K' := K') E ⧸ J) hz hL
    rw [Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  have hall : ∀ y (hy : y ∈ Algebra.adjoin k ((weightZeroPart (K' := K') E : Set K'') ∪ H.χ '' torificChartMonoid (positiveOrthant H.s) H.wt g)),
      (⟨y, hy⟩ : monomialChart H g) ∈ differentialMemSubring I N := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | ⟨z, hz, rfl⟩
      · exact mem_subring_of_coe_eq (differentialMemSubring I N) rfl (hE0 ⟨y, hy⟩)
      · exact hchi z hz _
    | algebraMap a => exact mem_subring_of_coe_eq (differentialMemSubring I N) rfl (hE0 ⟨algebraMap k K'' a, (weightZeroPart (K' := K') E).algebraMap_mem a⟩)
    | add y z hy hz ihy ihz => exact mk_add_mem_subring (differentialMemSubring I N) hy hz _ ihy ihz
    | mul y z hy hz ihy ihz => exact mk_mul_mem_subring (differentialMemSubring I N) hy hz _ ihy ihz
  intro ω
  have hsp : ω ∈ Submodule.span (monomialChart H g ⧸ I) (Set.range (KaehlerDifferential.D ℤ (monomialChart H g ⧸ I))) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine (Submodule.span_le.2 ?_) hsp
  rintro _ ⟨z, rfl⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact hall a.1 a.2

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.TorificChartMonoid
