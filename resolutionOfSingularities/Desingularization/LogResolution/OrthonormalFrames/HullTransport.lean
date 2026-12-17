import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.OrthonormalFrames.HullOverIsometry
import Desingularization.CompleteValuedFields.AdmissibleSubst
import Desingularization.CompleteValuedFields.SubstAlgHom
open MvPowerSeries
open scoped NNReal

universe u
namespace Desingularization.LogResolution.DeckTransformations.TrivialValuedPBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

theorem isPBasis_ringEquiv_comp {p : ℕ} {R R' : Type u} [CommRing R] [CommRing R'] {ι ι' : Type} [Fintype ι]
    [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (φ : R ≃+* R') (e : ι' ≃ ι) {t : ι → R}
    (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => φ (t (e i))) := by
  intro f
  obtain ⟨a, ha, hu⟩ := h (φ.symm f)
  have key : ∀ b : (ι → Fin p) → R,
      φ (∑ I, (∏ i, t i ^ (I i : ℕ)) * b I ^ p) =
        ∑ J : ι' → Fin p, (∏ i, φ (t (e i)) ^ (J i : ℕ)) * φ (b (fun i => J (e.symm i))) ^ p := by
    intro b
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl _)) _ _ fun I => ?_
    simp only [map_mul, map_pow, map_prod, Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply]
    congr 1
    exact (Equiv.prod_comp e (fun i => φ (t i) ^ (I i : ℕ))).symm
  refine ⟨fun J => φ (a (fun i => J (e.symm i))), ?_, ?_⟩
  · have h1 := congrArg φ ha
    rw [RingEquiv.apply_symm_apply] at h1
    rw [h1, key]
  · intro a' ha'
    have hb : φ.symm f = ∑ I : ι → Fin p, (∏ i, t i ^ (I i : ℕ)) * (fun I : ι → Fin p => φ.symm (a' (fun i => I (e i)))) I ^ p := by
      apply φ.injective
      rw [RingEquiv.apply_symm_apply, key, ha']
      refine Fintype.sum_congr _ _ fun J => ?_
      simp only [RingEquiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    have h2 := hu _ hb
    funext J
    have h3 := congrFun h2 (fun i => J (e.symm i))
    simp only [Equiv.symm_apply_apply] at h3
    rw [← h3, RingEquiv.apply_symm_apply]

theorem mem_closure_pow_union_pBasis {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [CharP K p] (kap : Subfield K) {e : ℕ}
    (s : Fin e → kap) (hs : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p s) (m : ℕ) (c : kap) :
    (c : K) ∈ Subfield.closure (Set.range (fun x : kap => (x : K) ^ p ^ m) ∪ Set.range (fun i => (s i : K))) := by
  induction m generalizing c with
  | zero => exact Subfield.subset_closure (Or.inl ⟨c, by simp⟩)
  | succ m ih =>
    obtain ⟨d, hd, -⟩ := hs c
    rw [hd]
    push_cast
    refine sum_mem fun I _ => mul_mem ?_ ?_
    · exact prod_mem fun i _ => _root_.pow_mem
        (Subfield.subset_closure (Set.mem_union_right _ (Set.mem_range_self (f := fun i => (s i : K)) i))) _
    · have hF : Subfield.closure (Set.range (fun x : kap => (x : K) ^ p ^ m) ∪ Set.range (fun i => (s i : K))) ≤
          (Subfield.closure (Set.range (fun x : kap => (x : K) ^ p ^ (m + 1)) ∪
            Set.range (fun i => (s i : K)))).comap (frobenius K p) := by
        rw [Subfield.closure_le]
        rintro _ (⟨x, rfl⟩ | ⟨i, rfl⟩)
        · refine Subfield.subset_closure (Or.inl ⟨x, ?_⟩)
          simp only [frobenius_def]; rw [← pow_mul, pow_succ]
        · simp only [SetLike.mem_coe, Subfield.mem_comap, frobenius_def]
          exact _root_.pow_mem
            (Subfield.subset_closure (Set.mem_union_right _ (Set.mem_range_self (f := fun i => (s i : K)) i))) _
      have h1 := hF (ih (d I))
      rwa [Subfield.mem_comap, frobenius_def] at h1

theorem exists_finset_closure_pow_of_pow_mem {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [CharP K p] (kap : Subfield K) {e : ℕ}
    (s : Fin e → kap) (hs : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p s)
    (hfg : ∃ S : Finset K, Subfield.closure ((kap : Set K) ∪ (S : Set K)) = ⊤) (M : Subfield K) (a : ℕ)
    (hM : ∀ g : K, g ^ p ^ a ∈ M) :
    ∃ T : Finset K, (∀ x ∈ T, x ∈ M) ∧
      ∀ x ∈ M, x ∈ Subfield.closure (Set.range (fun c : kap => (c : K) ^ p ^ a) ∪ (T : Set K)) := by
  classical
  obtain ⟨S, hS⟩ := hfg
  set κ : Set K := Set.range (fun c : kap => (c : K) ^ p ^ a) with hκ
  set L : Subfield K := Subfield.closure (κ ∪ (S.image (fun y => y ^ p ^ a) : Set K)) with hL
  have hLM : L ≤ M := by
    rw [hL, Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | hy)
    · exact hM _
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact hM _
  have hpow : ∀ x : K, x ^ p ^ a ∈ L := by
    intro x
    have hle : Subfield.closure ((kap : Set K) ∪ (S : Set K)) ≤ L.comap (iterateFrobenius K p a) := by
      rw [Subfield.closure_le]
      rintro y (hy | hy)
      · show iterateFrobenius K p a y ∈ L
        rw [iterateFrobenius_def]
        exact Subfield.subset_closure (Or.inl ⟨⟨y, hy⟩, rfl⟩)
      · show iterateFrobenius K p a y ∈ L
        rw [iterateFrobenius_def]
        exact Subfield.subset_closure (Or.inr (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hy))))
    have hx : x ∈ Subfield.closure ((kap : Set K) ∪ (S : Set K)) := by rw [hS]; trivial
    have h1 := hle hx
    rwa [Subfield.mem_comap, iterateFrobenius_def] at h1
  set Gs : Set K := Set.range (fun i => (s i : K)) ∪ (S : Set K) with hGs
  have hGfin : Gs.Finite := (Set.finite_range _).union S.finite_toSet
  have hint : ∀ x ∈ Gs, IsIntegral L x := fun x _ => by
    refine ⟨Polynomial.X ^ p ^ a - Polynomial.C ⟨x ^ p ^ a, hpow x⟩,
      Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    exact sub_self _
  have htop : IntermediateField.adjoin L Gs = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hle : Subfield.closure ((kap : Set K) ∪ (S : Set K)) ≤ (IntermediateField.adjoin L Gs).toSubfield := by
      rw [Subfield.closure_le]
      rintro y (hy | hy)
      · have h1 := mem_closure_pow_union_pBasis kap s hs a ⟨y, hy⟩
        refine (Subfield.closure_le.2 ?_) h1
        rintro _ (⟨c, rfl⟩ | ⟨i, rfl⟩)
        · exact (IntermediateField.adjoin L Gs).algebraMap_mem ⟨_, Subfield.subset_closure (Or.inl ⟨c, rfl⟩)⟩
        · exact IntermediateField.subset_adjoin L Gs (Or.inl ⟨i, rfl⟩)
      · exact IntermediateField.subset_adjoin L Gs (Or.inr hy)
    have hx : x ∈ Subfield.closure ((kap : Set K) ∪ (S : Set K)) := by rw [hS]; trivial
    exact hle hx
  haveI : Finite Gs := hGfin.to_subtype
  have hfd : FiniteDimensional L (IntermediateField.adjoin L Gs) :=
    IntermediateField.finiteDimensional_adjoin hint
  rw [htop] at hfd
  haveI : FiniteDimensional L K := IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  let M' : IntermediateField L K := M.toIntermediateField (fun x => hLM x.2)
  obtain ⟨T, hT⟩ := IntermediateField.fg_of_noetherian M'
  refine ⟨S.image (fun y => y ^ p ^ a) ∪ T, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx; exact hM y
    · have h1 : x ∈ M' := hT ▸ IntermediateField.subset_adjoin L _ (Finset.mem_coe.2 hx)
      exact h1
  · intro x hx
    have hxM' : x ∈ M' := hx
    rw [← hT] at hxM'
    have hLZ : ∀ y : L, algebraMap L K y ∈ Subfield.closure (κ ∪ ((S.image (fun y => y ^ p ^ a) ∪ T : Finset K) : Set K)) := by
      intro y
      refine Subfield.closure_mono ?_ y.2
      rw [Finset.coe_union]
      exact Set.union_subset_union_right _ Set.subset_union_left
    let Z : IntermediateField L K :=
      (Subfield.closure (κ ∪ ((S.image (fun y => y ^ p ^ a) ∪ T : Finset K) : Set K))).toIntermediateField hLZ
    have hTZ : IntermediateField.adjoin L (T : Set K) ≤ Z := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      exact Subfield.subset_closure (Or.inr (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hy))))
    exact hTZ hxM'

theorem essFiniteType_of_subset_closure {k K : Type u} [Field k] [Field K] [Algebra k K] (M : IntermediateField k K) (κ : Set K)
    (T : Finset K) (hT : ∀ x ∈ T, x ∈ M) (hM : ∀ x ∈ M, x ∈ Subfield.closure (κ ∪ (T : Set K)))
    (κM : Subfield M) (hκM : ∀ c ∈ κ, ∃ hc : c ∈ M, (⟨c, hc⟩ : M) ∈ κM) : Algebra.EssFiniteType κM M := by
  classical
  suffices hfg : (⊤ : IntermediateField κM M).FG by
    have : Algebra.EssFiniteType κM (⊤ : IntermediateField κM M) := IntermediateField.essFiniteType_iff.2 hfg
    exact Algebra.EssFiniteType.of_surjective
      (IntermediateField.topEquiv : (⊤ : IntermediateField κM M) ≃ₐ[κM] M).toAlgHom
      IntermediateField.topEquiv.surjective
  refine ⟨T.subtype (· ∈ M), ?_⟩
  rw [eq_top_iff]
  intro y _
  set A := IntermediateField.adjoin κM ((T.subtype (· ∈ M) : Finset M) : Set M) with hA
  have hle : Subfield.closure (κ ∪ (T : Set K)) ≤ A.toSubfield.map (M.val : M →+* K) := by
    rw [Subfield.closure_le]
    rintro c (hc | hc)
    · obtain ⟨hcM, hcκ⟩ := hκM c hc
      exact Subfield.mem_map.2 ⟨⟨c, hcM⟩, A.algebraMap_mem ⟨_, hcκ⟩, rfl⟩
    · exact Subfield.mem_map.2 ⟨⟨c, hT c hc⟩,
        IntermediateField.subset_adjoin κM _ (Finset.mem_coe.2 (Finset.mem_subtype.2 hc)), rfl⟩
  obtain ⟨z, hz, hzy⟩ := Subfield.mem_map.1 (hle (hM y y.2))
  have : z = y := Subtype.ext hzy
  rw [← this]; exact hz

end Desingularization.LogResolution.DeckTransformations.TrivialValuedPBasis

namespace Desingularization.LogResolution.DeckTransformations.TrivialValuedPBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]

theorem exists_trivialValued_pBasis_subfield_of_pow_mem {p : ℕ} [Fact p.Prime] [CharP K p] {v : Valuation K ℝ≥0} (G : GroundField p K v) (ι : K →ₐ[k] P)
    (hv : ∀ g, ‖ι g‖ = v g) (M B₀ : IntermediateField k K) (a : ℕ) (hM : ∀ g : K, g ^ p ^ a ∈ M) {m : ℕ}
    (Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (ρ : ℝ)
    (hcl : ∀ b : Fin G.e, Desingularization.NonarchimedeanAnalysis.supNorm (Ψ ⟨(G.s b : K) ^ p ^ a, hM _⟩ - C (ι ((G.s b : K) ^ p ^ a))) ≤ ρ) :
    ∃ (κM : Subfield M) (e0 e'' : ℕ) (s0 : Fin e0 → κM) (ss : Fin e'' → κM),
      Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss) ∧ (∀ i, ((s0 i : M) : K) ∈ B₀) ∧ Algebra.EssFiniteType κM M ∧
      (∀ c : κM, c ≠ 0 → ‖ι ((c : M) : K)‖ = 1) ∧ ∀ b, Desingularization.NonarchimedeanAnalysis.supNorm (Ψ (ss b : M) - C (ι ((ss b : M) : K))) ≤ ρ := by
  classical
  let φ : G.kap →+* M := ((iterateFrobenius K p a).comp G.kap.subtype).codRestrict M
    (fun c => by rw [RingHom.comp_apply, iterateFrobenius_def]; exact hM _)
  have hφ : ∀ c : G.kap, ((φ c : M) : K) = (c : K) ^ p ^ a := fun c => by
    simp only [φ, RingHom.codRestrict_apply, RingHom.comp_apply, iterateFrobenius_def]; rfl
  let eφ : G.kap ≃+* φ.fieldRange := φ.rangeRestrictFieldEquiv
  have heφ : ∀ c, (((eφ c : φ.fieldRange) : M) : K) = (c : K) ^ p ^ a := fun c => hφ c
  refine ⟨φ.fieldRange, 0, G.e, Fin.elim0, fun b => eφ (G.s b), ?_, fun i => i.elim0, ?_, ?_, ?_⟩
  · have h1 := isPBasis_ringEquiv_comp (p := p) eφ (Equiv.emptySum (Fin 0) (Fin G.e)) G.pb
    convert h1 using 1
    funext i
    rcases i with i | i
    · exact i.elim0
    · rfl
  · obtain ⟨T, hT, hMT⟩ := exists_finset_closure_pow_of_pow_mem G.kap G.s G.pb G.fg M.toSubfield a hM
    refine essFiniteType_of_subset_closure M _ T hT hMT _ ?_
    rintro _ ⟨c, rfl⟩
    exact ⟨hM _, ⟨c, Subtype.ext (hφ c)⟩⟩
  · intro c hc
    obtain ⟨d, hd⟩ := RingHom.mem_fieldRange.1 c.2
    have hd0 : (d : K) ≠ 0 := by
      intro h0
      apply hc
      have : d = 0 := Subtype.ext h0
      apply Subtype.ext
      rw [← hd, this, map_zero]
      rfl
    have hc' : ((c : M) : K) = (d : K) ^ p ^ a := by rw [← hd, hφ]
    rw [hc', hv, map_pow, G.triv _ d.2 hd0]
    simp
  · intro b
    have h1 : ((eφ (G.s b) : φ.fieldRange) : M) = ⟨(G.s b : K) ^ p ^ a, hM _⟩ := Subtype.ext (heφ _)
    rw [h1]
    exact hcl b

theorem supNorm_sub_C_le_of_restrictToFiber {M : IntermediateField k K} {n j : ℕ} (e : Fin (n - j) ≃ Desingularization.NonarchimedeanAnalysis.FrameIndex n j)
    (Φ : M →ₐ[k] MvPowerSeries (Fin n) P) (Ψ₀ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)
    (hrel : ∀ h I, coeff I (Ψ₀ h) = coeff (Finsupp.mapDomain e I) (restrictToFiber (j := j) (Φ h))) (h : M) (c : P)
    (C0 : ℝ) (hb : ∀ I, ‖coeff I (Φ h)‖ ≤ C0) (ρ : ℝ) (hρ : Desingularization.NonarchimedeanAnalysis.supNorm (restrictToFiber (j := j) (Φ h) - C c) ≤ ρ) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Ψ₀ h - C c) ≤ ρ := by
  classical
  have hbdd : BddAbove (Set.range fun I => ‖coeff I (restrictToFiber (j := j) (Φ h) - C c)‖) := by
    refine ⟨C0 + ‖c‖, ?_⟩
    rintro _ ⟨I, rfl⟩
    dsimp only
    rw [map_sub]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact hb (Finsupp.mapDomain Subtype.val I)
    · rw [coeff_C]
      split_ifs <;> simp
  apply ciSup_le
  intro I
  refine le_trans (le_of_eq ?_) ((le_ciSup hbdd (Finsupp.mapDomain e I)).trans hρ)
  have hiff : Finsupp.mapDomain e I = 0 ↔ I = 0 :=
    ⟨fun h0 => Finsupp.mapDomain_injective e.injective (h0.trans Finsupp.mapDomain_zero.symm),
      fun h0 => by rw [h0, Finsupp.mapDomain_zero]⟩
  simp only [map_sub, hrel, coeff_C, hiff]

theorem supNorm_top_sub_C_le [IsUltrametricDist P] {M B₀ : IntermediateField k K} {m : ℕ} (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (ι : K →ₐ[k] P)
    (Ψ₀ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (Ψ : (⊤ : IntermediateField k K) →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (hΨ₀ : IsUniversalPolydisc ι M B₀ Ψ₀)
    (hΨ : IsUniversalPolydisc ι ⊤ B₀ Ψ) (x : K) (hx : x ∈ M) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Ψ ⟨x, trivial⟩ - C (ι x)) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (Ψ₀ ⟨x, hx⟩ - C (ι x)) := by
  obtain ⟨τ, hτ, hτeq⟩ := hΨ₀.max (MoveAlongIsometry.bigExtensionOfIsometry hP (AlgHom.id k P) (fun _ => rfl)) m
    (Ψ.comp (IntermediateField.inclusion le_top))
    (fun h => hΨ.const _) (fun h I => hΨ.contr _ I) (fun h hB => hΨ.base _ hB)
  have e1 : Ψ ⟨x, trivial⟩ = subst τ (Ψ₀ ⟨x, hx⟩) := by
    have h2 := hτeq ⟨x, hx⟩
    have hid : map ((MoveAlongIsometry.bigExtensionOfIsometry hP (AlgHom.id k P) (fun _ => rfl)).i : P →+* P) (Ψ₀ ⟨x, hx⟩) =
        Ψ₀ ⟨x, hx⟩ := by
      ext n; simp only [coeff_map]; rfl
    rw [hid] at h2
    exact h2
  have h0 : ∀ l, constantCoeff (τ l) = 0 := fun l => (hτ l).2
  have hS := hasSubst_of_constantCoeff_zero h0
  have e2 : Ψ ⟨x, trivial⟩ - C (ι x) = subst τ (Ψ₀ ⟨x, hx⟩ - C (ι x)) := by
    rw [e1, subst_sub hS, subst_C]
  have hbdd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ₀ ⟨x, hx⟩ - C (ι x)) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨_, fun I => hΨ₀.contr _ I⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
  rw [e2, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le (ρ := 0) (fun l => ⟨(hτ l).1, by rw [h0]; simp⟩) le_rfl zero_le_one hbdd

theorem supNorm_sub_C_pow_pBasis_le {p : ℕ} {v : Valuation K ℝ≥0} (G : GroundField p K v) (ι : K →ₐ[k] P) {n : ℕ} {t : Fin n → K}
    {s e' j : ℕ} (hF : ValuedPBasisFrame k p v G t s e') (hs : s ≤ j) (S : TangentModelData p ι t j) (Ψ₀ : S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)
    (ee : Fin (n - j) ≃ Desingularization.NonarchimedeanAnalysis.FrameIndex n j)
    (hrel : ∀ h I, coeff I (Ψ₀ h) = coeff (Finsupp.mapDomain ee I) (restrictToFiber (j := j) (S.Φ h)))
    (hΨ₀ : IsUniversalPolydisc ι S.M (baseSubfield k t j) Ψ₀) (ρ : ℝ)
    (hρ : ∀ (b : ℕ) (hb : s + b < n), b < e' → j ≤ s + b →
      Desingularization.NonarchimedeanAnalysis.supNorm (restrictToFiber (j := j) (S.Φ ⟨t ⟨s + b, hb⟩ ^ p ^ S.a, S.pow_mem _⟩) - C (ι (t ⟨s + b, hb⟩ ^ p ^ S.a))) ≤ ρ) :
    ∀ b : Fin G.e, Desingularization.NonarchimedeanAnalysis.supNorm (Ψ₀ ⟨(G.s b : K) ^ p ^ S.a, S.pow_mem _⟩ - C (ι ((G.s b : K) ^ p ^ S.a))) ≤ max ρ 0 := by
  intro b
  obtain ⟨e0, d0, r, he, hsd, hn, hGs, -⟩ := hF.lay
  have hB : ∀ x : K, x ∈ baseSubfield k t j →
      Desingularization.NonarchimedeanAnalysis.supNorm (Ψ₀ ⟨x ^ p ^ S.a, S.pow_mem _⟩ - C (ι (x ^ p ^ S.a))) ≤ max ρ 0 := by
    intro x hx
    have h1 : Ψ₀ ⟨x ^ p ^ S.a, S.pow_mem _⟩ = C (ι (x ^ p ^ S.a)) := hΨ₀.base _ (pow_mem hx _)
    rw [h1, sub_self]
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    simp [Desingularization.NonarchimedeanAnalysis.supNorm]
  have hmemB : ∀ m : Fin n, (m : ℕ) < j → t m ∈ baseSubfield k t j := fun m hm =>
    IntermediateField.subset_adjoin k _ ⟨m, hm, rfl⟩
  have hg := hGs b
  by_cases hb0 : (b : ℕ) < e0
  · rw [if_pos hb0] at hg
    have hbn : (b : ℕ) < n := by omega
    have hgt : (G.s b : K) = t ⟨b, hbn⟩ := hg.trans (dif_pos hbn)
    rw [hgt]
    exact hB _ (hmemB _ (by simp only; omega))
  · rw [if_neg hb0] at hg
    have hbn : s + ((b : ℕ) - e0) < n := by have := b.2; omega
    have hgt : (G.s b : K) = t ⟨s + ((b : ℕ) - e0), hbn⟩ := hg.trans (dif_pos hbn)
    rw [hgt]
    by_cases hj' : s + ((b : ℕ) - e0) < j
    · exact hB _ (hmemB _ hj')
    · exact (supNorm_sub_C_le_of_restrictToFiber ee S.Φ Ψ₀ hrel _ _ _ (fun I => S.vc.contr _ I) ρ
        (hρ _ hbn (by have := b.2; omega) (by omega))).trans (le_max_left _ _)

end
end Desingularization.LogResolution.DeckTransformations.TrivialValuedPBasis

namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations.MoveAlongIsometry

theorem hullsExistAfterExtension {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hExistsHull : ExistsHull k p) (hFiberUniversalPolydisc : FiberIsPolydisc k p) (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hBE : FiberSystems.ExistsBigIsometricExtension k) :
    HullsExistAfterExtension k p := by
  intro K P _ _ _ _ _ v G ι n t s e' j hj S κ w β hv hF hs hP hJ hSm hH3 hSt
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨ee, Ψ₀, Ψ, hrel, hΨ₀, hΨ, hC₀, hC, hJP⟩ :=
    hFiberUniversalPolydisc K P v G ι hF.vff hF.thick hv hSm n t s e' j hj S hF hs hP
  obtain ⟨hJ₀, hJ⟩ := hJP hJ
  obtain ⟨ρ, hρ1, hρ⟩ := hH3
  have hcl₀ := TrivialValuedPBasis.supNorm_sub_C_pow_pBasis_le G ι hF hs S Ψ₀ ee hrel hΨ₀ ρ hρ
  have hcl : ∀ b : Fin G.e,
      Desingularization.NonarchimedeanAnalysis.supNorm (Ψ ⟨(G.s b : K) ^ p ^ S.a, trivial⟩ - C (ι ((G.s b : K) ^ p ^ S.a))) ≤ max ρ 0 :=
    fun b => (TrivialValuedPBasis.supNorm_top_sub_C_le hP ι Ψ₀ Ψ hΨ₀ hΨ _ (S.pow_mem _)).trans (hcl₀ b)
  have hρ' : max ρ 0 < 1 := max_lt hρ1 one_pos
  obtain ⟨κa, e0a, ea, s0a, ssa, hpa, hs0a, hfa, hta, hca⟩ :=
    TrivialValuedPBasis.exists_trivialValued_pBasis_subfield_of_pow_mem G ι hv S.M (baseSubfield k t j) S.a S.pow_mem Ψ₀ _ hcl₀
  obtain ⟨Ea, Ha, Ψa, hΨa, hOa⟩ :=
    hExistsHull K P v G ι hF.vff hF.thick hv hSm hP S.M (baseSubfield k t j) S.a (n - j) Ψ₀ S.pow_mem hΨ₀ hJ₀ hC₀
      κa e0a ea s0a ssa (max ρ 0) hρ' hpa hs0a hfa hta hca
  obtain ⟨κb, e0b, eb, s0b, ssb, hpb, hs0b, hfb, htb, hcb⟩ :=
    TrivialValuedPBasis.exists_trivialValued_pBasis_subfield_of_pow_mem G ι hv ⊤ (baseSubfield k t j) S.a (fun _ => trivial) Ψ _ hcl
  obtain ⟨Eb, Hb, Ψb, hΨb, hOb⟩ :=
    hExistsHull K P v G ι hF.vff hF.thick hv hSm hP ⊤ (baseSubfield k t j) S.a (n - j) Ψ (fun _ => trivial) hΨ hJ hC
      κb e0b eb s0b ssb (max ρ 0) hρ' hpb hs0b hfb htb hcb
  obtain ⟨E₁, fa, fb, hfa, hfb, hfa1, hfb1⟩ := exists_common_isometric_extension hAm hBE Ea Eb
  refine ⟨E₁, fun E e he hec M η g Ψ' hM hg hgη hΨ' => ?_⟩
  rcases hM with rfl | rfl
  · exact exists_isHullOver_of_isometry (e.comp fa) (fun x => by rw [AlgHom.comp_apply, he, hfa])
      (fun c => by rw [AlgHom.comp_apply, hfa1, hec]) g hg η hgη hΨ₀ hΨa hOa hΨ'
  · exact exists_isHullOver_of_isometry (e.comp fb) (fun x => by rw [AlgHom.comp_apply, he, hfb])
      (fun c => by rw [AlgHom.comp_apply, hfb1, hec]) g hg η hgη hΨ hΨb hOb hΨ'

end Desingularization.LogResolution.DeckTransformations
