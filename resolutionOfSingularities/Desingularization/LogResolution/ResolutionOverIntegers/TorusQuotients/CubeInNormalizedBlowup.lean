import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeBlowupIdealHomogeneity
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [Algebra K K''] [Algebra K' K'']
  [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']

theorem comapBase_comapBase (R : Subalgebra k K'') : comapBase (K := K) (comapBase (K := K') R) = comapBase (K := K) R := by
  ext x
  simp only [comapBase, Subalgebra.mem_comap, IsScalarTower.coe_toAlgHom']
  rw [← IsScalarTower.algebraMap_apply K K' K'']
end

theorem mul_mem_idealMul {k L : Type u} [CommRing k] [Field L] [Algebra k L] {I J : IdealSheaf k L} {R : Subalgebra k L}
    {a b : L} (ha : a ∈ I R) (hb : b ∈ J R) : a * b ∈ idealMul I J R :=
  Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [Algebra K K''] [Algebra K' K'']
  [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']

theorem cube_subset_normalizedBlowup_cubeBlowupIdeal (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hIc : IntegralClosureProperties k) (hN : NormalizedBlowupProperties k) (hTV : ProdAffineSpaceIsNormalVariety k)
    (F₀ : EquivariantBoundaryVariety k K 0) (l : ℕ) (X' : FrameOverBase F₀ l K') (c₀ : ℕ) (μ : K'') (M : IdealSheaf k K) (I₀ : IdealSheaf k K')
    (htr : Transcendental K' μ) (hadj : IntermediateField.adjoin K' {μ} = ⊤)
    (hopen : IsOpenSubspace X'.F.X (normalizedBlowup (prodAffineSpace F₀.X X'.v) I₀))
    (hMe : ∀ R' ∈ X'.F.X, ∀ R ∈ F₀.X, Dominates (comapBase R') R → idealIntegralClosure R (M R) = idealIntegralClosure R (idealPow F₀.π c₀ R))
    (hIdl : IsCoherentIdeal (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ))
        (cubeBlowupIdeal (prodAffineSpace F₀.X X'.v) I₀ F₀.X M μ))
    (hcv : IsNormalVariety (cube X'.F.X X'.F.π c₀ μ)) :
    cube X'.F.X X'.F.π c₀ μ ⊆ normalizedBlowup (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ))
      (cubeBlowupIdeal (prodAffineSpace F₀.X X'.v) I₀ F₀.X M μ) := by
  intro R'' hR''
  have : FaithfulSMul k K' := CubeExtension.faithfulSMul_extensionField (K := K)
  have : FaithfulSMul k K'' := CubeExtension.faithfulSMul_extensionField (K := K)
  obtain ⟨hYv, hch⟩ := hTV K K' F₀.X l X'.v F₀.var X'.indep X'.gen
  have hY''v : IsNormalVariety (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ : Fin (l + 1) → K'')) := by
    rw [prodAffineSpace_snoc_eq_productAffineLine hB hV hYv hch μ]; exact CubeVariety.isNormalVariety_productAffineLine hB hV hYv htr hadj
  have hμ0 : μ ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
  have hR''loc : IsLocalSubalgebra R'' := NormalizedBlowupCalculus.isLocalSubalgebra_of_mem hB hV hcv hR''
  have hR''N : IsNormal R'' := NormalizedBlowupCalculus.isNormal_of_mem hB hV hcv hR''
  obtain ⟨⟨R₁, hR₁, j₁, hj₁, hj₁0, A₁, hA₁, hR''A₁, hdR''R₁⟩, hcub⟩ := hR''
  subst hA₁
  obtain ⟨B₁, -, hB₁X, hR₁B⟩ := hR₁
  have hR₁loc := (hB.spec_iff.1 hR₁B).1
  have hB₁R₁ : B₁ ≤ comapBase R₁ :=
    ToricExtensionNormalizedBlowup.mapToExtensionField_le_iff.1 ((CubeVariety.mapToExtensionField_le_adjoinElement B₁ μ).trans (CubeExtension.le_of_mem_spec hR₁B))
  obtain ⟨RX, ⟨hRXB, hdRX⟩, -⟩ := hB.centre (CubeExtension.isLocalSubalgebra_comapBase hR₁loc) hB₁R₁
  have hRX : RX ∈ X'.F.X := hB₁X hRXB
  have hRXloc := (hB.spec_iff.1 hRXB).1
  obtain ⟨RY, hRY, j₀, hj₀, hj₀0, A₀, hA₀, hRXA₀, hdRXRY⟩ := hopen.1 hRX
  subst hA₀
  obtain ⟨A', hA'c, hA'X, hRYB⟩ := id hRY
  have d1 : Dominates (comapBase (K := K') R'') RX := CubeVariety.dominates_trans (CubeVariety.dominates_comapBase hdR''R₁) hdRX
  have d2 : Dominates (comapBase (K := K') R'') RY := CubeVariety.dominates_trans d1 hdRXRY
  have hCe := adjoin_union_range_snoc_eq_adjoinElement (K' := K') (K'' := K'') A' X'.v μ
  have hμR'' : μ ∈ R'' := hdR''R₁.1 (CubeExtension.le_of_mem_spec hR₁B (CubeVariety.mem_adjoinElement_self B₁ μ))
  have hchlR'' : polynomialChart A' X'.v ≤ comapBase R'' := (CubeExtension.le_of_mem_spec hRYB).trans d2.1
  have hCR'' : Algebra.adjoin k (((mapToExtensionField (K' := K'') A' : Subalgebra k K'') : Set K'') ∪
      Set.range (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ : Fin (l + 1) → K'')) ≤ R'' := by
    rw [hCe, ToricExtensionNormalizedBlowup.adjoinElement_le_iff]; exact ⟨hchlR'', hμR''⟩
  obtain ⟨RYY, ⟨hRYYC, hdR''RYY⟩, -⟩ := hB.centre hR''loc hCR''
  have hRYY : RYY ∈ prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ : Fin (l + 1) → K'') :=
    ⟨A', hA'c, hA'X, hRYYC⟩
  have hRYYloc := (hB.spec_iff.1 hRYYC).1
  have hCRYY := CubeExtension.le_of_mem_spec hRYYC
  have hμRYY : μ ∈ RYY := hCRYY (Algebra.subset_adjoin (Or.inr ⟨Fin.last l, Fin.snoc_last _ _⟩))
  have hchlRYY : polynomialChart A' X'.v ≤ comapBase RYY := by
    rw [hCe] at hCRYY; exact ToricExtensionNormalizedBlowup.mapToExtensionField_le_iff.1 ((CubeVariety.mapToExtensionField_le_adjoinElement _ μ).trans hCRYY)
  obtain ⟨R0', ⟨hR0'B, hdR0'⟩, -⟩ := hB.centre (CubeExtension.isLocalSubalgebra_comapBase hRYYloc) hchlRYY
  have d3 : Dominates (comapBase (K := K') RYY) RY := by
    have e : R0' = RY := hV.dom_eq hYv ((show spec (polynomialChart A' X'.v) ⊆ prodAffineSpace F₀.X X'.v from
      fun R' hR' => ⟨A', hA'c, hA'X, hR'⟩) hR0'B)
      hRY (CubeExtension.isLocalSubalgebra_comapBase hR''loc) (CubeVariety.dominates_trans (CubeVariety.dominates_comapBase hdR''RYY) hdR0') d2
    exact e ▸ hdR0'
  have hA'RYY : A' ≤ comapBase (K := K) RYY := fun a ha => hCRYY (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩))
  obtain ⟨R₀, ⟨hR₀A', hdR₀⟩, -⟩ := hB.centre (CubeExtension.isLocalSubalgebra_comapBase hRYYloc) hA'RYY
  have hR₀ : R₀ ∈ F₀.X := hA'X hR₀A'
  have hA'RX : A' ≤ comapBase (K := K) RX := fun a ha =>
    hdRXRY.1 (CubeExtension.le_of_mem_spec hRYB (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)))
  have hdRXR₀ : Dominates (comapBase (K := K) RX) R₀ := by
    obtain ⟨R₀x, ⟨hR₀xA', hdR₀x⟩, -⟩ := hB.centre (CubeExtension.isLocalSubalgebra_comapBase hRXloc) hA'RX
    have dd : Dominates (comapBase (K := K) R'') (comapBase (K := K) RX) := by
      have := CubeVariety.dominates_comapBase (K := K) d1; rwa [comapBase_comapBase] at this
    have e : R₀x = R₀ := hV.dom_eq F₀.var (hA'X hR₀xA') hR₀ (CubeExtension.isLocalSubalgebra_comapBase hR''loc)
      (CubeVariety.dominates_trans dd hdR₀x) (CubeVariety.dominates_trans (CubeVariety.dominates_comapBase hdR''RYY) hdR₀)
    exact e ▸ hdR₀x
  have hR₀R'' : R₀ ≤ comapBase (K := K) R'' := fun a ha => hdR''RYY.1 (hdR₀.1 ha)
  have hqR'' : ∀ q ∈ idealPow F₀.π c₀ R₀, algebraMap K K'' q / μ ∈ R'' := by
    intro q hq
    have hq' : algebraMap K K' q ∈ idealPow X'.F.π c₀ RX := by
      refine algebraMap_mem_span_pow hdRXR₀.1 (P := F₀.π R₀) (Q := X'.F.π RX) (fun p hp => ?_) c₀ q hq
      rw [X'.piEq RX hRX]; exact Submodule.subset_span ⟨p, ⟨R₀, hR₀, hdRXR₀, hp⟩, rfl⟩
    have h1 : algebraMap K K'' q ∈ pullToExtension X'.F.X (idealPow X'.F.π c₀) R'' := by
      rw [IsScalarTower.algebraMap_apply K K' K'']
      exact Submodule.subset_span ⟨_, ⟨RX, hRX, d1, hq'⟩, rfl⟩
    exact div_mem_of_mem_spanIn_singleton hμ0 (hcub h1)
  have hMicl : ∀ m ∈ M R₀, m ∈ idealIntegralClosure R₀ (idealPow F₀.π c₀ R₀) := fun m hm => by
    rw [← hMe RX hRX R₀ hR₀ hdRXR₀]; exact hIc.span.2.2.1 (Submodule.subset_span hm)
  have hmR'' : ∀ m ∈ M R₀, algebraMap K K'' m / μ ∈ R'' := fun m hm =>
    algebraMap_div_mem_of_mem_integralClosure hB hIc (hMicl m hm) hR''N hR₀R'' hqR''
  have hj₀'' : algebraMap K' K'' j₀ ∈ pullToExtension (prodAffineSpace F₀.X X'.v) I₀ RYY :=
    Submodule.subset_span ⟨j₀, ⟨RY, hRY, d3, hj₀⟩, rfl⟩
  have hμcub : μ ∈ cubeIdeal F₀.X M 1 μ RYY := Submodule.subset_span (Or.inl rfl)
  have hj : algebraMap K' K'' j₀ * μ ∈ cubeBlowupIdeal (prodAffineSpace F₀.X X'.v) I₀ F₀.X M μ RYY := mul_mem_idealMul hj₀'' hμcub
  have hj0 : algebraMap K' K'' j₀ * μ ≠ 0 := mul_ne_zero ((_root_.map_ne_zero _).2 hj₀0) hμ0
  have hj₀0'' : algebraMap K' K'' j₀ ≠ 0 := (_root_.map_ne_zero _).2 hj₀0
  have hpY : pullToExtension (prodAffineSpace F₀.X X'.v) I₀ RYY = spanIn RYY (algebraMap K' K'' '' I₀ RY) :=
    pullToExtension_eq_spanIn_of_dominates hV hYv (CubeExtension.isLocalSubalgebra_comapBase hRYYloc) hRY d3
  have hpM : pullToExtension F₀.X (idealPow M 1) RYY = spanIn RYY (algebraMap K K'' '' idealPow M 1 R₀) :=
    pullToExtension_eq_spanIn_of_dominates hV F₀.var (CubeExtension.isLocalSubalgebra_comapBase hRYYloc) hR₀ hdR₀
  have hM1 : ∀ g ∈ idealPow M 1 R₀, g ∈ Submodule.span R₀ (M R₀) := fun g hg => by
    have : g ∈ ((Submodule.span R₀ (M R₀)) ^ 1 : Submodule R₀ K) := hg
    rwa [pow_one] at this
  have hAR'' : normalization (Algebra.adjoin k ((RYY : Set K'') ∪
      (fun f => f / (algebraMap K' K'' j₀ * μ)) '' cubeBlowupIdeal (prodAffineSpace F₀.X X'.v) I₀ F₀.X M μ RYY)) ≤ R'' := by
    refine normalization_le_of_isNormal hB (Algebra.adjoin_le (Set.union_subset (fun x hx => hdR''RYY.1 hx) ?_)) hR''N
    rintro _ ⟨x, hx, rfl⟩
    refine div_mem_of_mem_spanIn hdR''RYY.1 ?_ x hx
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [mul_div_mul_comm]
    refine R''.mul_mem ?_ ?_
    · rw [hpY] at ha
      refine div_mem_of_mem_spanIn hdR''RYY.1 ?_ a ha
      rintro _ ⟨f, hf, rfl⟩
      rw [← map_div₀]
      exact d1.1 (CubeExtension.le_of_mem_spec hRXA₀ (CubeExtension.le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))))
    · change b ∈ spanIn RYY ({μ} ∪ pullToExtension F₀.X (idealPow M 1) RYY) at hb
      refine div_mem_of_mem_spanIn hdR''RYY.1 ?_ b hb
      rintro s (hs | hs)
      · rw [Set.mem_singleton_iff.1 hs, div_self hμ0]; exact R''.one_mem
      · rw [hpM] at hs
        refine div_mem_of_mem_spanIn hdR''RYY.1 ?_ s hs
        rintro _ ⟨g, hg, rfl⟩
        have h2 := CubeExtension.algebraMap_mem_spanIn_image (K := K) (K' := K'') (R := R₀) (R' := R'') (fun a ha => hR₀R'' ha) (hM1 g hg)
        exact div_mem_of_mem_spanIn le_rfl (fun s' hs' => by obtain ⟨m, hm, rfl⟩ := hs'; exact hmR'' m hm) _ h2
  obtain ⟨Rs, ⟨hRsA, hdR''Rs⟩, -⟩ := hB.centre hR''loc hAR''
  have hARs := CubeExtension.le_of_mem_spec hRsA
  have hRYYRs : RYY ≤ Rs := fun x hx => hARs (CubeExtension.le_normalization _ (Algebra.subset_adjoin (Or.inl hx)))
  have hdivRs : ∀ x ∈ cubeBlowupIdeal (prodAffineSpace F₀.X X'.v) I₀ F₀.X M μ RYY, x / (algebraMap K' K'' j₀ * μ) ∈ Rs :=
    fun x hx => hARs (CubeExtension.le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)))
  have hdRsRYY : Dominates Rs RYY := ⟨hRYYRs, fun x hx => ⟨hRYYRs hx.1, fun hu =>
    (hdR''RYY.2 hx).2 ⟨hdR''Rs.1 hu.1, hu.2.1, hdR''Rs.1 hu.2.2⟩⟩⟩
  have hRsnbl : Rs ∈ normalizedBlowup (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ : Fin (l + 1) → K''))
      (cubeBlowupIdeal (prodAffineSpace F₀.X X'.v) I₀ F₀.X M μ) := ⟨RYY, hRYY, _, hj, hj0, _, rfl, hRsA, hdRsRYY⟩
  have hRsN : IsNormal Rs := NormalizedBlowupCalculus.isNormal_of_mem hB hV (hN.var hY''v hIdl).1 hRsnbl
  have hI₀Rs : ∀ f ∈ I₀ RY, algebraMap K' K'' (f / j₀) ∈ Rs := fun f hf => by
    have h := hdivRs _ (mul_mem_idealMul (Submodule.subset_span ⟨f, ⟨RY, hRY, d3, hf⟩, rfl⟩ :
      algebraMap K' K'' f ∈ pullToExtension (prodAffineSpace F₀.X X'.v) I₀ RYY) hμcub)
    rwa [mul_div_mul_right _ _ hμ0, ← map_div₀] at h
  have hMRs : ∀ m ∈ M R₀, algebraMap K K'' m / μ ∈ Rs := fun m hm => by
    have hm1 : m ∈ idealPow M 1 R₀ := by
      show m ∈ ((Submodule.span R₀ (M R₀)) ^ 1 : Submodule R₀ K)
      rw [pow_one]; exact Submodule.subset_span hm
    have hmc : algebraMap K K'' m ∈ cubeIdeal F₀.X M 1 μ RYY :=
      Submodule.subset_span (Or.inr (Submodule.subset_span ⟨m, ⟨R₀, hR₀, hdR₀, hm1⟩, rfl⟩))
    have h := hdivRs _ (mul_mem_idealMul hj₀'' hmc)
    rwa [mul_div_mul_left _ _ hj₀0''] at h
  have hRYRs : RY ≤ comapBase (K := K') Rs := fun x hx => hRYYRs (d3.1 hx)
  have hA₀Rs : normalization (Algebra.adjoin k ((RY : Set K') ∪ (fun f => f / j₀) '' I₀ RY)) ≤ comapBase (K := K') Rs :=
    normalization_le_comap_of_isNormal hB (Algebra.adjoin_le (Set.union_subset (fun x hx => hRYRs hx)
      (by rintro _ ⟨f, hf, rfl⟩; exact hI₀Rs f hf))) hRsN
  have hRXRs : RX ≤ comapBase (K := K') Rs := le_comap_of_mem_spec_of_isUnitIn hB hRXA₀ hA₀Rs
    (fun b hb hbu => isUnitIn_of_dominates hdR''Rs (hA₀Rs hb) (CubeVariety.isUnitIn_algebraMap_of_isUnitIn_comapBase (CubeVariety.isUnitIn_of_dominates d1 hbu)))
  have hμRs : μ ∈ Rs := hRYYRs hμRYY
  have hadjRs : adjoinElement B₁ μ ≤ Rs := ToricExtensionNormalizedBlowup.adjoinElement_le_iff.2 ⟨(CubeExtension.le_of_mem_spec hRXB).trans hRXRs, hμRs⟩
  have hR₁Rs : R₁ ≤ Rs := le_of_mem_spec_of_isUnitIn hB hR₁B hadjRs
    (fun b hb hbu => isUnitIn_of_dominates hdR''Rs (hadjRs hb) (CubeVariety.isUnitIn_of_dominates hdR''R₁ hbu))
  have hR₀Rs : R₀ ≤ comapBase (K := K) Rs := fun a ha => hRYYRs (hdR₀.1 ha)
  have hqRs : ∀ q ∈ idealPow F₀.π c₀ R₀, algebraMap K K'' q / μ ∈ Rs := fun q hq => by
    have hq2 : q ∈ idealIntegralClosure R₀ (M R₀) := by
      rw [hMe RX hRX R₀ hR₀ hdRXR₀]; exact hIc.span.2.2.1 (Submodule.subset_span hq)
    exact algebraMap_div_mem_of_mem_integralClosure hB hIc hq2 hRsN hR₀Rs hMRs
  have hπRX : X'.F.π RX = spanIn RX (algebraMap K K' '' F₀.π R₀) := by
    rw [X'.piEq RX hRX]; exact pullToExtension_eq_spanIn_of_dominates hV F₀.var (CubeExtension.isLocalSubalgebra_comapBase hRXloc) hR₀ hdRXR₀
  have hfRs : ∀ f ∈ idealPow X'.F.π c₀ RX, algebraMap K' K'' f / μ ∈ Rs := fun f hf => by
    have hf' : f ∈ ((Submodule.span RX (spanIn RX (algebraMap K K' '' F₀.π R₀))) ^ c₀ : Submodule RX K') := by
      have : f ∈ ((Submodule.span RX (X'.F.π RX)) ^ c₀ : Submodule RX K') := hf
      rwa [hπRX] at this
    have h1 := mem_spanIn_image_pow_of_mem_span_pow (R₀ := R₀) (R := RX) (F₀.π R₀) c₀ f hf'
    have h2 := CubeExtension.algebraMap_mem_spanIn_image (K := K') (K' := K'') (R := RX) (R' := Rs) (fun a ha => hRXRs ha) h1
    refine div_mem_of_mem_spanIn le_rfl ?_ _ h2
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rw [← IsScalarTower.algebraMap_apply K K' K'']
    exact hqRs q hq
  have hJ₁Rs : ∀ x ∈ cubeIdeal X'.F.X X'.F.π c₀ μ R₁, x / μ ∈ Rs := by
    intro x hx
    refine div_mem_of_mem_spanIn hR₁Rs ?_ x hx
    rintro s (hs | hs)
    · rw [Set.mem_singleton_iff.1 hs, div_self hμ0]; exact Rs.one_mem
    · rw [pullToExtension_eq_spanIn_of_dominates hV X'.F.var (CubeExtension.isLocalSubalgebra_comapBase hR₁loc) hRX hdRX] at hs
      refine div_mem_of_mem_spanIn hR₁Rs ?_ s hs
      rintro _ ⟨f, hf, rfl⟩
      exact hfRs f hf
  have hμj₁R'' : μ / j₁ ∈ R'' := CubeExtension.le_of_mem_spec hR''A₁
    (CubeExtension.le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨μ, Submodule.subset_span (Or.inl rfl), rfl⟩)))
  have hj₁μRs := hJ₁Rs j₁ hj₁
  have hU : IsUnitIn Rs (j₁ / μ) := isUnitIn_of_dominates hdR''Rs hj₁μRs
    ⟨hdR''Rs.1 hj₁μRs, div_ne_zero hj₁0 hμ0, by rw [inv_div]; exact hμj₁R''⟩
  have hμj₁Rs : μ / j₁ ∈ Rs := by have := hU.2.2; rwa [inv_div] at this
  have hA₁Rs : normalization (Algebra.adjoin k ((R₁ : Set K'') ∪
      (fun f => f / j₁) '' cubeIdeal X'.F.X X'.F.π c₀ μ R₁)) ≤ Rs := by
    refine normalization_le_of_isNormal hB (Algebra.adjoin_le (Set.union_subset (fun x hx => hR₁Rs hx) ?_)) hRsN
    rintro _ ⟨x, hx, rfl⟩
    have e : x / j₁ = x / μ * (μ / j₁) := by field_simp
    show x / j₁ ∈ Rs
    rw [e]; exact Rs.mul_mem (hJ₁Rs x hx) hμj₁Rs
  have hR''Rs : R'' ≤ Rs := le_of_mem_spec_of_isUnitIn hB hR''A₁ hA₁Rs
    (fun b hb hbu => isUnitIn_of_dominates hdR''Rs (hA₁Rs hb) hbu)
  have heq : R'' = Rs := le_antisymm hR''Rs hdR''Rs.1
  refine ⟨RYY, hRYY, _, hj, hj0, _, rfl, ?_, hdR''RYY⟩
  rw [heq]; exact hRsA
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart
