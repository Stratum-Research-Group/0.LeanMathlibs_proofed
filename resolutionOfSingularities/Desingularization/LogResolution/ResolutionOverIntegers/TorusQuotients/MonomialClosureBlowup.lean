import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialIdealProduct
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupMonomiality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase
universe u

section
variable {k K K'' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K''] [Algebra k K''] [Algebra K K'']
  [IsScalarTower k K K'']

theorem exists_boundaryMonoid_spanning_radiusTorsorIdeal (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) [FaithfulSMul k K] (F₀ : EquivariantBoundaryVariety k K 0) {l : ℕ}
    (w : Fin l → K'') (T : K'') (hw : ∀ i, w i ≠ 0) (hT : T ≠ 0) (e : ℕ) (b : Fin l → ℤ) (M : IdealSheaf k K)
    (hM : ∀ R ∈ F₀.X, IsMonomialIdealAt F₀.π M R) {R'' : Subalgebra k K''} (hR'' : R'' ∈ prodAffineSpace F₀.X (Fin.snoc w T)) :
    ∃ T₂ : Set K'', T₂ ⊆ radiusTorsorIdeal F₀.X M w T e b R'' ∩ boundaryMonoid (productBoundaryIdeal F₀.X F₀.π (Fin.snoc w T)) R'' ∧
      radiusTorsorIdeal F₀.X M w T e b R'' ⊆ spanIn R'' T₂ := by
  have hπsub := subset_of_isCoherentIdeal hV F₀.var F₀.idl
  have hbd := productBoundaryIdeal_subset hB hπsub hR''
  have hwM : ∀ i, w i ∈ boundaryMonoid (productBoundaryIdeal F₀.X F₀.π (Fin.snoc w T)) R'' := fun i => by
    simpa using apply_mem_boundaryMonoid_productBoundaryIdeal hB F₀ hπsub (Fin.snoc w T) hR'' (Fin.castSucc i) (by simpa using hw i)
  have hTM : T ∈ boundaryMonoid (productBoundaryIdeal F₀.X F₀.π (Fin.snoc w T)) R'' := by
    simpa using apply_mem_boundaryMonoid_productBoundaryIdeal hB F₀ hπsub (Fin.snoc w T) hR'' (Fin.last l) (by simpa using hT)
  have hQ : ∏ i, w i ^ (b i).toNat ∈ boundaryMonoid (productBoundaryIdeal F₀.X F₀.π (Fin.snoc w T)) R'' :=
    prod_mem_boundaryMonoid hbd _ _ fun i _ => pow_mem_boundaryMonoid hbd (hwM i) _
  have hg₀ : T ^ e * ∏ i, w i ^ (-b i).toNat ∈ boundaryMonoid (productBoundaryIdeal F₀.X F₀.π (Fin.snoc w T)) R'' :=
    mul_mem_boundaryMonoid (pow_mem_boundaryMonoid hbd hTM e) (prod_mem_boundaryMonoid hbd _ _ fun i _ => pow_mem_boundaryMonoid hbd (hwM i) _)
  refine ⟨{T ^ e * ∏ i, w i ^ (-b i).toNat} ∪ (fun f => f * ∏ i, w i ^ (b i).toNat) ''
    (algebraMap K K'' '' {m | ∃ R ∈ F₀.X, Dominates (comapBase R'') R ∧ m ∈ M R ∩ boundaryMonoid F₀.π R}), ?_, ?_⟩
  · rintro x (hx | ⟨_, ⟨m, ⟨R, hR, hd, hmM, hmm⟩, rfl⟩, rfl⟩)
    · rw [Set.mem_singleton_iff.1 hx]
      exact ⟨Submodule.subset_span (Or.inl rfl), hg₀⟩
    · refine ⟨Submodule.subset_span (Or.inr ⟨_, Submodule.subset_span ⟨m, ⟨R, hR, hd, hmM⟩, rfl⟩, rfl⟩), ?_⟩
      exact mul_mem_boundaryMonoid (algebraMap_mem_boundaryMonoid_of_dominates_base hB hV F₀ _ hR hR'' hd hmm) hQ
  · intro x hx
    have hx' : x ∈ Submodule.span R'' ({T ^ e * ∏ i, w i ^ (-b i).toNat} ∪
        (fun f => f * ∏ i, w i ^ (b i).toNat) '' pullToExtension F₀.X M R'') := hx
    show x ∈ Submodule.span R'' _
    refine (Submodule.span_le.2 ?_) hx'
    rintro y (hy | ⟨f, hf, rfl⟩)
    · exact Submodule.subset_span (Or.inl hy)
    · exact Submodule.span_mono Set.subset_union_right (mul_right_mem_spanIn_image (pullToExtension_subset_spanIn_boundaryMonoid hM R'' hf))
end

section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [Field K''] [Algebra k K''] [Algebra K K''] [Algebra K' K'']
  [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']

theorem algebraMap_mem_boundaryMonoid_snoc (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) [FaithfulSMul k K] (F₀ : EquivariantBoundaryVariety k K 0) {l : ℕ} (v : Fin l → K')
    (μ : K'') {R : Subalgebra k K'} (hR : R ∈ prodAffineSpace F₀.X v) {R'' : Subalgebra k K''}
    (hR'' : R'' ∈ prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (v i)) μ))
    (hd : Dominates (comapBase (K := K') R'') R) {m : K'} (hm : m ∈ boundaryMonoid (productBoundaryIdeal F₀.X F₀.π v) R) :
    algebraMap K' K'' m ∈ boundaryMonoid (productBoundaryIdeal F₀.X F₀.π (Fin.snoc (fun i => algebraMap K' K'' (v i)) μ)) R'' := by
  obtain ⟨hloc'', -⟩ := isLocalSubalgebra_and_dominates_of_mem_prodAffineSpace hB hR''
  obtain ⟨-, R₂, hR₂, hd₂⟩ := isLocalSubalgebra_and_dominates_of_mem_prodAffineSpace hB hR
  have hd₂'' : Dominates (comapBase (K := K) R'') R₂ := by
    have h3 := dominates_comapBase (K := K) hd
    rw [comapBase_comapBase] at h3
    exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.dominates_trans h3 hd₂
  have hπsub := subset_of_isCoherentIdeal hV F₀.var F₀.idl
  have hm'' : algebraMap K' K'' m ∈ R'' := hd.1 hm.1
  have hμR : μ ∈ R'' := by simpa using apply_mem_of_mem_prodAffineSpace hB hR'' (Fin.last l)
  have hP : ∏ i, (Fin.snoc (fun i => algebraMap K' K'' (v i)) μ : Fin (l + 1) → K'') i =
      algebraMap K' K'' (∏ i, v i) * μ := by
    rw [Fin.prod_univ_castSucc]; simp [map_prod]
  refine ⟨hm'', (map_ne_zero _).2 hm.2.1, ?_⟩
  intro g hg
  refine spanIn_subset_radicalIn_singleton hm'' ?_ hg
  rintro _ ⟨g₁, hg₁, rfl⟩
  refine spanIn_subset_radicalIn_singleton hm'' ?_
    (mul_right_mem_spanIn_image (P := ∏ i, (Fin.snoc (fun i => algebraMap K' K'' (v i)) μ : Fin (l + 1) → K'') i) hg₁)
  rintro _ ⟨_, ⟨f, ⟨R₃, hR₃, hd₃, hf⟩, rfl⟩, rfl⟩
  have heq : R₃ = R₂ := hV.dom_eq F₀.var hR₃ hR₂ (isLocalSubalgebra_comapBase hloc'') hd₃ hd₂''
  subst heq
  have hf' : algebraMap K K' f ∈ pullToExtension F₀.X F₀.π R := Submodule.subset_span ⟨f, ⟨R₃, hR₃, hd₂, hf⟩, rfl⟩
  have hb : algebraMap K K' f * ∏ i, v i ∈ productBoundaryIdeal F₀.X F₀.π v R := Submodule.subset_span ⟨_, hf', rfl⟩
  obtain ⟨-, n, hn⟩ := hm.2.2 hb
  have hup := algebraMap_mem_spanIn_image (K := K') (K' := K'') (R := R) (R' := R'') (fun a ha => hd.1 ha) hn
  rw [Set.image_singleton] at hup
  obtain ⟨c, hc⟩ := mem_spanIn_singleton_iff.1 hup
  have hfR : algebraMap K K'' f ∈ R'' := hd₂''.1 (hπsub R₃ hR₃ hf)
  refine ⟨R''.mul_mem hfR (Subalgebra.prod_mem _ fun i _ => apply_mem_of_mem_prodAffineSpace hB hR'' i), n,
    mem_spanIn_singleton_iff.2 ⟨c * ⟨μ ^ n, R''.pow_mem hμR n⟩, ?_⟩⟩
  simp only [Subalgebra.coe_mul]
  rw [hP, IsScalarTower.algebraMap_apply K K' K'' f, ← mul_assoc, ← map_mul, mul_pow, ← map_pow, ← hc]; ring

theorem isMonomialIdealAt_cubeBlowupIdeal (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) [FaithfulSMul k K] (F₀ : EquivariantBoundaryVariety k K 0) {l : ℕ}
    (v : Fin l → K') (μ : K'') (hμ : μ ≠ 0) (I₀ : IdealSheaf k K')
    (hI₀ : ∀ R ∈ prodAffineSpace F₀.X v, IsMonomialIdealAt (productBoundaryIdeal F₀.X F₀.π v) I₀ R) (M : IdealSheaf k K)
    (hM : ∀ R ∈ F₀.X, IsMonomialIdealAt F₀.π M R) {R'' : Subalgebra k K''}
    (hR'' : R'' ∈ prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (v i)) μ)) :
    IsMonomialIdealAt (productBoundaryIdeal F₀.X F₀.π (Fin.snoc (fun i => algebraMap K' K'' (v i)) μ))
      (cubeBlowupIdeal (prodAffineSpace F₀.X v) I₀ F₀.X M μ) R'' := by
  have hπsub := subset_of_isCoherentIdeal hV F₀.var F₀.idl
  have hMone : ∀ R ∈ F₀.X, idealPow M 1 R = M R := fun R hR => idealPow_one ⟨_, hM R hR⟩
  have hpu : pullToExtension F₀.X (idealPow M 1) R'' = pullToExtension F₀.X M R'' := pullToExtension_congr hMone R''
  unfold cubeBlowupIdeal
  refine isMonomialIdealAt_idealMul (T₁ := algebraMap K' K'' '' {m | ∃ R ∈ prodAffineSpace F₀.X v, Dominates (comapBase R'') R ∧
      m ∈ I₀ R ∩ boundaryMonoid (productBoundaryIdeal F₀.X F₀.π v) R})
    (T₂ := {μ} ∪ algebraMap K K'' '' {m | ∃ R ∈ F₀.X, Dominates (comapBase R'') R ∧ m ∈ M R ∩ boundaryMonoid F₀.π R})
    ?_ (pullToExtension_subset_spanIn_boundaryMonoid hI₀ R'') ?_ ?_
  · rintro _ ⟨m, ⟨R, hR, hd, hmI, hmM⟩, rfl⟩
    exact ⟨Submodule.subset_span ⟨m, ⟨R, hR, hd, hmI⟩, rfl⟩, algebraMap_mem_boundaryMonoid_snoc hB hV F₀ v μ hR hR'' hd hmM⟩
  · rintro x (hx | ⟨m, ⟨R, hR, hd, hmM, hmm⟩, rfl⟩)
    · rw [Set.mem_singleton_iff.1 hx]
      refine ⟨Submodule.subset_span (Or.inl rfl), ?_⟩
      simpa using apply_mem_boundaryMonoid_productBoundaryIdeal hB F₀ hπsub _ hR'' (Fin.last l) (by simpa using hμ)
    · refine ⟨Submodule.subset_span (Or.inr ?_), algebraMap_mem_boundaryMonoid_of_dominates_base hB hV F₀ _ hR hR'' hd hmm⟩
      rw [hpu]; exact Submodule.subset_span ⟨m, ⟨R, hR, hd, hmM⟩, rfl⟩
  · intro x hx
    have hx' : x ∈ Submodule.span R'' ({μ} ∪ pullToExtension F₀.X (idealPow M 1) R'') := hx
    rw [hpu] at hx'
    show x ∈ Submodule.span R'' _
    refine (Submodule.span_le.2 ?_) hx'
    rintro y (hy | hy)
    · exact Submodule.subset_span (Or.inl hy)
    · exact Submodule.span_mono Set.subset_union_right (pullToExtension_subset_spanIn_boundaryMonoid hM R'' hy)

theorem isMonomialIdealAt_radiusTorsorBlowupIdeal (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) [FaithfulSMul k K] (F₀ : EquivariantBoundaryVariety k K 0) {l : ℕ}
    (v : Fin l → K') (hv : ∀ i, v i ≠ 0) (T : K'') (hT : T ≠ 0) (e : ℕ) (b : Fin l → ℤ) (I₀ : IdealSheaf k K')
    (hI₀ : ∀ R ∈ prodAffineSpace F₀.X v, IsMonomialIdealAt (productBoundaryIdeal F₀.X F₀.π v) I₀ R) (M : IdealSheaf k K)
    (hM : ∀ R ∈ F₀.X, IsMonomialIdealAt F₀.π M R) {R'' : Subalgebra k K''}
    (hR'' : R'' ∈ prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (v i)) T)) :
    IsMonomialIdealAt (productBoundaryIdeal F₀.X F₀.π (Fin.snoc (fun i => algebraMap K' K'' (v i)) T))
      (radiusTorsorBlowupIdeal (prodAffineSpace F₀.X v) I₀ F₀.X M (fun i => algebraMap K' K'' (v i)) T e b) R'' := by
  obtain ⟨T₂, h2, h2'⟩ := exists_boundaryMonoid_spanning_radiusTorsorIdeal hB hV F₀ (fun i => algebraMap K' K'' (v i)) T
    (fun i => (map_ne_zero _).2 (hv i)) hT e b M hM hR''
  unfold radiusTorsorBlowupIdeal
  refine isMonomialIdealAt_idealMul (T₁ := algebraMap K' K'' '' {m | ∃ R ∈ prodAffineSpace F₀.X v, Dominates (comapBase R'') R ∧
      m ∈ I₀ R ∩ boundaryMonoid (productBoundaryIdeal F₀.X F₀.π v) R}) ?_ (pullToExtension_subset_spanIn_boundaryMonoid hI₀ R'') h2 h2'
  rintro _ ⟨m, ⟨R, hR, hd, hmI, hmM⟩, rfl⟩
  exact ⟨Submodule.subset_span ⟨m, ⟨R, hR, hd, hmI⟩, rfl⟩, algebraMap_mem_boundaryMonoid_snoc hB hV F₀ v T hR hR'' hd hmM⟩
end

theorem cubeOpenInMonomialBlowupOfMonomialClosure_of_cubeIdeal (k : Type u) [CommRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hG : CubeOpenInBlowupOfCubeIdeal k) :
    CubeOpenInMonomialBlowupOfMonomialClosure k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ F₀ l X' c₀ μ G'' M hc htr hadj hprin hdeg hμ hMi hMm hMe
  obtain ⟨I₀, hIi, hIinv, hImono, hIopen⟩ := X'.exists_isOpenSubspace_normalizedBlowup
  obtain ⟨h1, h2, h3⟩ := hG K K' K'' F₀ l X' c₀ μ G'' M I₀ hc htr hadj hprin hdeg hμ hIi hIinv hImono hIopen
    hMi hMm hMe
  refine ⟨_, h1, h2, fun R'' hR'' => ?_, h3⟩
  exact isMonomialIdealAt_cubeBlowupIdeal hB hV F₀ X'.v μ (fun h => htr (by rw [h]; exact isAlgebraic_zero)) I₀ hImono M hMm hR''

theorem radiusTorsorMonomialBlowupOfMonomialClosure_of_torsorIdeal (k : Type u) [CommRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hG : RadiusTorsorOpenInBlowupOfTorsorIdeal k) :
    RadiusTorsorOpenInMonomialBlowupOfMonomialClosure k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ F₀ l X' Nn Dd r T G'' a d b M hr hprin hN hD hNi hDi hND hmon hd hn
    htr hadj hdeg hT1 hMi hMm hMe
  obtain ⟨I₀, hIi, hIinv, hImono, hIopen⟩ := X'.exists_isOpenSubspace_normalizedBlowup
  obtain ⟨h1, h2, h3⟩ := hG K K' K'' F₀ l X' Nn Dd r T G'' a d b M I₀ hr hprin hN hD hNi hDi hND hmon hd hn htr hadj
    hdeg hT1 hIi hIinv hImono hIopen hMi hMm hMe
  refine ⟨_, h1, h2, fun R'' hR'' => ?_, h3⟩
  exact isMonomialIdealAt_radiusTorsorBlowupIdeal hB hV F₀ X'.v (fun i => X'.indep.ne_zero i) T
    (fun h => htr (by rw [h]; exact isAlgebraic_zero)) (r * d) b I₀ hImono M hMm hR''

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupMonomiality
