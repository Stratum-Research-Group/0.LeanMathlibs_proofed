import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.CodimensionBound
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DegreeZeroPart
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RenameEquivAppend
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CompositionExpansionCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RenameVariablesNonUnits
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainsAndGaussPoints
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.CodimensionBound

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

section
variable {K : Type u} [Field K]

theorem homogenizedSum_map_of_map_C {σ σ' : Type} (φ : MvPowerSeries σ K →+* MvPowerSeries σ' K)
    (hC : ∀ c : K, φ (C c) = C c) {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (D : ℕ)
    (F G : Fin ρ → MvPowerSeries σ K) :
    homogenizedSum q D (fun i => φ (F i)) (fun i => φ (G i)) = φ (homogenizedSum q D F G) := by
  unfold homogenizedSum
  simp only [map_sum, map_mul, map_prod, map_pow, hC]

theorem inrDegreeZeroPart_C {σ β : Type} (c : K) :
    DegreeZeroParts.inrDegreeZeroPart (C c : MvPowerSeries (σ ⊕ β) K) = C c := by
  classical
  ext d
  rw [DegreeZeroParts.coeff_inrDegreeZeroPart]
  split_ifs with h
  · rfl
  · rw [coeff_C, if_neg]
    rintro rfl
    exact h fun b => rfl

theorem renameVars_inl_C {σ β : Type} (c : K) :
    renameVars (Sum.inl : σ → σ ⊕ β) (C c : MvPowerSeries σ K) = C c := by
  rw [MonomialProductsOnBoxes.renameVars_eq_rename Sum.inl_injective, MvPowerSeries.c_eq_algebraMap, AlgHom.commutes,
    ← MvPowerSeries.c_eq_algebraMap]

theorem homogenizedSum_renameVars_inl {σ β : Type} {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (D : ℕ)
    (F G : Fin ρ → MvPowerSeries σ K) :
    homogenizedSum q D (fun i => renameVars (Sum.inl : σ → σ ⊕ β) (F i)) (fun i => renameVars Sum.inl (G i)) =
      renameVars Sum.inl (homogenizedSum q D F G) := by
  simp only [MonomialProductsOnBoxes.renameVars_eq_rename Sum.inl_injective]
  exact homogenizedSum_map_of_map_C (MvPowerSeries.rename _).toRingHom (fun c => by
    show MvPowerSeries.rename _ (C c) = C c
    rw [MvPowerSeries.c_eq_algebraMap, AlgHom.commutes, ← MvPowerSeries.c_eq_algebraMap]) q D F G

theorem inrDegreeZeroPart_compExpansion {σ β : Type} (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries β K)
    (h0 : ∀ f, constantCoeff (τ₂ f) = f) (x : K) :
    DegreeZeroParts.inrDegreeZeroPart (compExpansion τ₁ τ₂ x) = renameVars Sum.inl (τ₁ x) := by
  ext d
  rw [DegreeZeroParts.coeff_inrDegreeZeroPart]
  by_cases h : ∀ b, d (Sum.inr b) = 0
  · have h2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 := by
      ext b; simpa using h b
    rw [if_pos h, CongruenceModNonUnits.coeff_compExpansion, h2, coeff_zero_eq_constantCoeff_apply, h0,
      CongruenceModNonUnits.coeff_renameVars_inl_of_snd_eq_zero _ _ h2]
  · rw [if_neg h]
    have h2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 ≠ 0 := by
      intro h2; apply h; intro b
      have := congrArg (fun g => g b) h2
      simpa using this
    exact (CongruenceModNonUnits.coeff_renameVars_inl_eq_zero _ _ h2).symm

theorem hasUnitCoeff_of_inrDegreeZeroPart_eq {k : Type u} [Field k] [Algebra k K] {σ β : Type} {z : Subalgebra k K}
    {F : MvPowerSeries σ K} {F' : MvPowerSeries (σ ⊕ β) K}
    (h : DegreeZeroParts.inrDegreeZeroPart F' = renameVars Sum.inl F) (hu : HasUnitCoeff z F) : HasUnitCoeff z F' := by
  classical
  obtain ⟨d, hd⟩ := hu
  refine ⟨Finsupp.mapDomain Sum.inl d, ?_⟩
  have hz : ∀ b, (Finsupp.mapDomain Sum.inl d : σ ⊕ β →₀ ℕ) (Sum.inr b) = 0 := by
    intro b
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨a, ha⟩
    exact Sum.inl_ne_inr ha
  have := congrArg (coeff (Finsupp.mapDomain Sum.inl d)) h
  rw [DegreeZeroParts.coeff_inrDegreeZeroPart, if_pos hz, MonomialProductsOnBoxes.coeff_renameVars_mapDomain Sum.inl_injective] at this
  rw [this]; exact hd

theorem hasCoeffsIn_mul {k : Type u} [Field k] [Algebra k K] {σ : Type} {z : Subalgebra k K}
    {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (z : Set K) G) :
    HasCoeffsIn (z : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun x _ => Subalgebra.mul_mem _ (hF _) (hG _)

theorem renameEquiv_C_mul {σ σ' : Type} (e : σ ≃ σ') (c : K) (S : MvPowerSeries σ K) :
    renameEquiv K e (C c * S) = C c * renameEquiv K e S := by
  rw [map_mul, MvPowerSeries.c_eq_algebraMap, AlgEquiv.commutes, ← MvPowerSeries.c_eq_algebraMap]

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem exists_mem_rel_of_forall₂ {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, R a b
  | _, _, List.Forall₂.nil => fun b hb => by simp at hb
  | a :: l₁, b' :: l₂, List.Forall₂.cons h hs => fun b hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, List.mem_cons_self .., h⟩
    · obtain ⟨a', ha', h'⟩ := exists_mem_rel_of_forall₂ hs b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem isMember_of_isPresentationWordAt {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {c : PresentationChain F V} {z : Subalgebra k K}
    {l : List (LocalPresentation k K)} (hl : c.IsPresentationWordAt z l) : ∀ p ∈ l, IsMember c z p := by
  obtain ⟨l', rfl, h⟩ := hl
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact Or.inl rfl
  · obtain ⟨m, hm, hpm⟩ := exists_mem_rel_of_forall₂ h p hp
    exact Or.inr ⟨m, hm, hpm⟩

theorem hasUnitCoeff_compExpansion {σ β : Type} {z : Subalgebra k K}
    (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries β K) (h0 : ∀ f, constantCoeff (τ₂ f) = f) (x : K)
    (h : HasUnitCoeff z (τ₁ x)) : HasUnitCoeff z (compExpansion τ₁ τ₂ x) :=
  hasUnitCoeff_of_inrDegreeZeroPart_eq (inrDegreeZeroPart_compExpansion τ₁ τ₂ h0 x) h

theorem hasUnitCoeff_compExpansion_of_ratiosAlgIndependent {σ β : Type} {z : Subalgebra k K} (τ₁ : K → MvPowerSeries σ K)
    (τ₂ : K → MvPowerSeries β K) (h0 : ∀ f, constantCoeff (τ₂ f) = f) {ρ : ℕ} (n x n' x' : Fin ρ → K)
    (h : RatiosAlgIndependent z (fun i => C (n i)⁻¹ * τ₁ (x i)) (fun i => C (n' i)⁻¹ * τ₁ (x' i))) :
    (∀ i, HasUnitCoeff z (C (n' i)⁻¹ * compExpansion τ₁ τ₂ (x' i))) ∧
    ∀ (D : ℕ) (q : MvPolynomial (Fin ρ) K), (∀ α, q.coeff α ∈ z) → (∃ α, IsUnitIn z (q.coeff α)) →
      (∀ i, q.degreeOf i ≤ D) →
      HasUnitCoeff z (homogenizedSum q D (fun i => C (n i)⁻¹ * compExpansion τ₁ τ₂ (x i)) (fun i => C (n' i)⁻¹ * compExpansion τ₁ τ₂ (x' i))) := by
  have hb : ∀ (a y : K), DegreeZeroParts.inrDegreeZeroPart (C a * compExpansion τ₁ τ₂ y : MvPowerSeries (σ ⊕ β) K) =
      renameVars Sum.inl (C a * τ₁ y) := by
    intro a y
    rw [DegreeZeroParts.inrDegreeZeroPart_mul, inrDegreeZeroPart_C, inrDegreeZeroPart_compExpansion τ₁ τ₂ h0, MonomialProductsOnBoxes.renameVars_mul Sum.inl_injective, renameVars_inl_C]
  refine ⟨fun i => hasUnitCoeff_of_inrDegreeZeroPart_eq (hb _ _) (h.1 i).2.2, ?_⟩
  intro D q hq hu hdeg
  refine hasUnitCoeff_of_inrDegreeZeroPart_eq ?_ (h.2 D q hq hu hdeg)
  rw [← homogenizedSum_renameVars_inl, ← DegreeZeroParts.inrDegreeZeroPartHom_apply, ← homogenizedSum_map_of_map_C DegreeZeroParts.inrDegreeZeroPartHom (fun c => inrDegreeZeroPart_C c)]
  simp only [DegreeZeroParts.inrDegreeZeroPartHom_apply, hb]

theorem hasCoeffsIn_C_inv_mul_wordExpansion_mul (hA : PowerSeriesMapProperties k) (l : List (LocalPresentation k K)) {z : Subalgebra k K} {n u : K} (hn : n ≠ 0)
    (hu : u ∈ z) (hK : Preserves (wordExpansion l).τ (z : Set K)) (hS : IsUnitMultiple (z : Set K) (wordExpansion l).τ n) :
    HasCoeffsIn (z : Set K) (C n⁻¹ * (wordExpansion l).τ (n * u)) := by
  obtain ⟨τ, hτ, -⟩ := hA.word_hom l
  obtain ⟨U, hU, -, hUe⟩ := hS
  have : C n⁻¹ * (wordExpansion l).τ (n * u) = U * (wordExpansion l).τ u := by
    rw [← hτ, map_mul, hτ, hτ, hUe, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
  rw [this]
  exact hasCoeffsIn_mul hU (hK u hu)

theorem rankCodimAt_append_of_preserves (hA : PowerSeriesMapProperties k) {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c c' : PresentationChain F V) (m₀ : PresentationFamily V)
    (htor : c'.tor = c.tor) (hM : c'.M = c.M ++ [m₀]) {z : Subalgebra k K} {p₀ : LocalPresentation k K} (hp₀ : p₀ ∈ m₀.presentationsAt z)
    (hkeep : ∀ p, IsMember c' z p → Preserves p.τ (z : Set K))
    (hsc : ∀ p, IsMember c' z p → ∀ m ∈ monomials (pullback F.X F.π) z, IsUnitMultiple (z : Set K) p.τ m) (m : ℕ) :
    RankCodimAt c z m → RankCodimAt c' z m := by
  rintro (hU | ⟨l, hl, ρ, n, u, n', u', htr, hcond, hrank⟩)
  · left
    obtain ⟨mm, hmm, p, hp, hu⟩ := hU
    exact ⟨mm, by rw [hM]; exact List.mem_append_left _ hmm, p, hp, hu⟩
  · right
    have hl' : c'.IsPresentationWordAt z (l ++ [p₀]) := by
      obtain ⟨l₁, rfl, h⟩ := hl
      exact ⟨l₁ ++ [p₀], by rw [htor]; rfl, by
        rw [hM]; exact List.rel_append h (List.Forall₂.cons hp₀ List.Forall₂.nil)⟩
    have hmem := isMember_of_isPresentationWordAt hl'
    have hK : Preserves (wordExpansion (l ++ [p₀])).τ (z : Set K) :=
      hA.word_keeps _ z.zero_mem fun p hp => hkeep p (hmem p hp)
    have hS : ∀ mm ∈ monomials (pullback F.X F.π) z, IsUnitMultiple (z : Set K) (wordExpansion (l ++ [p₀])).τ mm := fun mm hmm =>
      hA.word_scales _ (fun p hp => hkeep p (hmem p hp)) fun p hp => hsc p (hmem p hp) mm hmm
    have hpart := hasUnitCoeff_compExpansion_of_ratiosAlgIndependent (wordExpansion l).τ p₀.τ p₀.id0 n (fun i => n i * u i) n' (fun i => n' i * u' i) hrank
    have hF : ∀ (a y : K), C a * (wordExpansion (l ++ [p₀])).τ y =
        renameEquiv K (CongruenceModNonUnits.wordAppendVarsEquiv p₀ l).symm (C a * compExpansion (wordExpansion l).τ p₀.τ y) := by
      intro a y; rw [CongruenceModNonUnits.wordExpansion_append_singleton, renameEquiv_C_mul]
    refine ⟨l ++ [p₀], hl', ρ, n, u, n', u', htr, fun i => ?_, ⟨fun i => ⟨?_, ?_, ?_⟩, ?_⟩⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcond i
      refine ⟨h1, h2, h3, h4, ?_, ?_⟩
      · rw [CongruenceModNonUnits.wordExpansion_append_singleton]
        exact CongruenceModNonUnits.hasUnitCoeff_renameEquiv _ (hasUnitCoeff_compExpansion _ _ p₀.id0 _ h5)
      · rw [CongruenceModNonUnits.wordExpansion_append_singleton]
        exact CongruenceModNonUnits.hasUnitCoeff_renameEquiv _ (hasUnitCoeff_compExpansion _ _ p₀.id0 _ h6)
    · exact hasCoeffsIn_C_inv_mul_wordExpansion_mul hA _ (hcond i).1.2.1 (hcond i).2.2.1 hK (hS _ (hcond i).1)
    · exact hasCoeffsIn_C_inv_mul_wordExpansion_mul hA _ (hcond i).2.1.2.1 (hcond i).2.2.2.1 hK (hS _ (hcond i).2.1)
    · show HasUnitCoeff z (C (n' i)⁻¹ * (wordExpansion (l ++ [p₀])).τ (n' i * u' i))
      rw [hF]; exact CongruenceModNonUnits.hasUnitCoeff_renameEquiv _ (hpart.1 i)
    · intro D q hq hu hdeg
      simp only [hF]
      rw [CongruenceModNonUnits.homogenizedSum_renameEquiv]
      exact CongruenceModNonUnits.hasUnitCoeff_renameEquiv _ (hpart.2 D q hq hu hdeg)

end

section
variable (k : Type u) [Field k]

def AppendStableMemberPreservesCodimLE : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : TorusVarietyWithBoundary k K j) (W V : BirationalSpace k K)
    (c c' : PresentationChain F V) (m₀ : PresentationFamily V) (W' : BirationalSpace k K), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V →
  (W' = V ∨ ∃ J, IsStable c V J ∧ m₀.StabilizesIdeal V J ∧ IsCosupportedIn V J (pullback F.X F.π) ∧ W' = normalizedBlowup V J) →
  c'.tor = c.tor → c'.M = c.M ++ [m₀] →
  ∀ w ∈ F.tube V, ∀ m : ℕ, c.HasCodimLE W' w m → c'.HasCodimLE W' w m

theorem appendStableMemberPreservesCodimLE [Desingularization.LogResolution.FFiniteCharPos k] (hM : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties k) (hV : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.VarietyProperties k) (hN : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties k) (hch : ChainProperties k)
    (hA : PowerSeriesMapProperties k) (hCR : RankCodimOfCodimLE k) (hRC : CodimLEOfRankCodim k) : AppendStableMemberPreservesCodimLE k := by
  intro K _ _ j F W V c c' m₀ W' hmod hopen hinv hW' htor hMc w hw m hcod
  have hz : ∃ z ∈ W', w.HasCenterOn z := by
    rcases hcod with ⟨R, hR, hc, -⟩ | ⟨R, hR, hc, -⟩ <;> exact ⟨R, hR, hc⟩
  obtain ⟨z, hzW, hc⟩ := hz
  have hCA : RankCodimAt c z m := hCR K j F W V c W' hmod hopen hinv
    (hW'.imp id (by rintro ⟨J, h1, -, h2, h3⟩; exact ⟨J, h1, h2, h3⟩)) w hw z hzW hc m hcod
  have hWv : IsNormalSeparatedVariety W := (hM.var hmod).1
  rcases hW' with rfl | ⟨J, hInv, hst, hcos, rfl⟩
  · have hVv : IsNormalSeparatedVariety W' := hV.openVar K W' W hWv hopen ⟨z, hzW⟩
    obtain ⟨i, hi⟩ := m₀.cover z hzW
    have hp₀ : m₀.p i ∈ m₀.presentationsAt z := ⟨i, rfl, z, hi, le_rfl, subset_rfl⟩
    refine hRC K j F W W' c' W' hmod hopen hinv (Or.inl rfl) w hw z hzW hc m ?_
    exact rankCodimAt_append_of_preserves hA c c' m₀ htor hMc hp₀ (fun p hp => (hch.mapsCoeffsInto_of_isMember c' hVv hinv hzW hp).1)
      (fun p hp mm hmm => ((hch.pi c' hmod hopen hinv).2 z hzW p hp).2 mm hmm) m hCA
  · have hzn := hzW
    obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := hzW
    have hVv : IsNormalSeparatedVariety V := hV.openVar K V W hWv hopen ⟨R, hR⟩
    obtain ⟨i, hi⟩ := m₀.cover R hR
    have hp₀ : m₀.p i ∈ m₀.presentationsAt z := ⟨i, rfl, R, hi, hdom⟩
    have hInv' : IsStable c' V J := ⟨hInv.1, hInv.2.1, fun mm hmm => by
      rw [hMc] at hmm
      rcases List.mem_append.1 hmm with h | h
      · exact hInv.2.2 mm h
      · rw [List.mem_singleton] at h; subst h; exact hst⟩
    have hpt : IsPoint z := by
      obtain ⟨A, hA', hzA, -⟩ := hV.pt (hN.var hVv hInv.1).1 hzn
      exact ⟨A, hA', hzA⟩
    have hkeep : ∀ p, IsMember c' z p → Preserves p.τ (z : Set K) := fun p hp =>
      (hch.isEquivariant_and_blowup_of_isStable c' hVv hinv hInv').2 z hzn p hp
    refine hRC K j F W V c' (normalizedBlowup V J) hmod hopen hinv (Or.inr ⟨J, hInv', hcos, rfl⟩) w hw z hzn hc m ?_
    exact rankCodimAt_append_of_preserves hA c c' m₀ htor hMc hp₀ hkeep
      (fun p hp mm hmm => (hch.mono_eqv c' hmod hopen hinv z hpt ⟨R, hR, hdom⟩ p hp (hkeep p hp)).2 mm hmm) m hCA

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.CodimensionBound
