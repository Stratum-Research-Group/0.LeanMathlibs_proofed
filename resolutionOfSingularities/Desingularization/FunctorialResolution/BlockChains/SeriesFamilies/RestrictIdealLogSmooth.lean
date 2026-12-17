import Desingularization.SemistableReduction.SeriesFamilies.RestrictIdealLogSmooth
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallPresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.SemistableReduction.Cubes
universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.RestrictionPreservesUnitCondition.logSmooth_restrictIdeal_inducedWord_of_isUnit (hBase : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hCoherentIdealProperties : CoherentIdealProperties k) (hIcl : IntegralClosureProperties k) (hCoeffSpanProperties : CoeffSpanProperties k) (hKeep : CoeffPreservationProperties k)
    (hTor : HasTorusPresentations k) (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hSubm : LogSubmersiveOfIsUnitLogJacobian k) (hSubmTay : LogSubmersiveTaylorSubstitution k) (hIndF : ResidueMapInducedPresentationProperties k) (hTay : LogCharts.ExistsUniqueTaylorMapAtPoint k)
    (hCB : ConsequencesOfCut k) (hTS : StratumSncForTrace k) (hSncLogCoordProperties : SncLogCoordProperties k) (hRB : NormalizedClosureProperties k)
    (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ξ : Subalgebra k A.K) (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K')
    (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (r c : ℕ) (hξ : ξ ∈ A.space) (hρ : IsResidueMap ξ ρ) (hS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (closureIdeal ξ)) (hφ : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStablePrincipal A φ)
    (h1 : (1 : A.K) ∈ φ ξ) (hcut : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c) (hU : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.SncWhereRadiusUnit A)
    (R' : Subalgebra k K') (hR' : R' ∈ restrictSpace A.space ρ) (R : Subalgebra k A.K) (hB : LiesOverPoint A.space ρ R' R)
    (m : PresentationFamily A.F.X) (hm : m ∈ A.c.M) (q : LocalPresentation k A.K) (hq : q ∈ m.presentationsAt R) (t' q' : LocalPresentation k K')
    (ht : Induces ξ ρ A.c.tor t') (hq' : Induces ξ ρ q q') (hT : Desingularization.LogRegularModels.IsUnitIn R' q'.T) :
    IsLogSubmersive (restrictIdeal A.space ρ φ) R' (composeList [t', q']) := by
  classical
  have hX : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  have hinv : A.F.G.IsCoveredByInvariantCharts A.space := A.F.inv
  have hπ : Desingularization.LogRegularModels.IsCoherentIdeal A.space A.F.π := A.F.idl
  obtain ⟨hRX, hRξ, hdom⟩ := hB
  have hφI : Desingularization.LogRegularModels.IsCoherentIdeal A.space φ := hφ.1.1.1
  obtain ⟨g, hg⟩ := hφ.2 R hRX
  have hgφ : g ∈ φ R := by rw [hg]; exact mem_spanIn_of_mem R rfl
  have hgR : g ∈ R := idealSheaf_apply_subset hVar hCoherentIdealProperties hX hφI hRX hgφ
  have hgξ : g ∈ ξ := hRξ hgR
  have hgu : Desingularization.LogRegularModels.IsUnitIn ξ g := by
    have h2 : (1 : A.K) ∈ Desingularization.LogRegularModels.spanIn ξ {g} := by
      rw [hCoherentIdealProperties.gen hX hφI hRX hξ hRξ, hg] at h1
      exact spanIn_subset_spanIn (spanIn_mono_subalgebra hRξ _) h1
    obtain ⟨h, hh, he⟩ := mem_spanIn_singleton_iff.mp h2
    exact isUnitIn_of_mul_eq_one hgξ hh (by rw [he]; ring)
  have hMt : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember A.c R A.c.tor := Or.inl rfl
  have hMq : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember A.c R q := Or.inr ⟨m, hm, hq⟩
  obtain ⟨hkt, htT, -⟩ := hChF.mapsCoeffsInto_of_isMember A.c hX hinv hRX hMt
  obtain ⟨hkq, hqT, -⟩ := hChF.mapsCoeffsInto_of_isMember A.c hX hinv hRX hMq
  have hRpt : IsPoint R := isPoint_of_mem hVar hX hRX
  obtain ⟨hRL, hRN, -⟩ := hBase.pt hRpt
  have hqTu : Desingularization.LogRegularModels.IsUnitIn R q.T := by
    obtain ⟨-, -, ⟨hTξ, hT'⟩, -⟩ := hq'
    by_contra hn
    have h2 := mem_nonUnits_residueImage hρ hRξ hRL ⟨q.T, hTξ⟩ ⟨hqT, hn⟩
    apply (hdom.2 h2).2; rw [← hT']; exact hT
  have hps : Desingularization.LogRegularModels.pullback A.F.X A.F.π R = A.F.π R := hCoherentIdealProperties.pull_self hX hπ hRX
  have hsnc : Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R := by unfold Desingularization.LogRegularModels.IsRegularWithNormalCrossings; rw [hps]; exact hU R hRX m hm q hq hqTu
  obtain ⟨C, hC⟩ := hsnc
  have hE : IsEssentiallyFiniteType R := isEssentiallyFiniteType_of_mem hVar hX hRX
  have hπR : Desingularization.LogRegularModels.pullback A.F.X A.F.π R ⊆ R := by rw [hps]; exact idealSheaf_apply_subset hVar hCoherentIdealProperties hX hπ hRX
  have hne : ∃ f ∈ Desingularization.LogRegularModels.pullback A.F.X A.F.π R, f ≠ 0 := by
    obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hTe⟩ := hCoherentIdealProperties.at_pt (isOpenIn_self hVar hX) hπ hRX
    exact ⟨f, by rw [hps, hTe]; exact mem_spanIn_of_mem R hfT, hf0⟩
  obtain ⟨τ, hτ, hτm⟩ := hCoeffSpanProperties.word_hom [A.c.tor, q]
  have hkR : PreservesCoeffs τ R := preservesCoeffs_congr hτ (hCoeffSpanProperties.word_keeps _ R.zero_mem (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h <;> rw [h]
    exacts [hkt, hkq]))
  have hkπt : PreservesCoeffs A.c.tor.τ (A.F.π R) := (hTor.invIdl_iff A.c.isTor hinv hπ).mp A.F.πinv R hRX
  have hbd : ∀ f ∈ Desingularization.LogRegularModels.pullback A.F.X A.F.π R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback A.F.X A.F.π R)) (τ f) := by
    have hk : PreservesCoeffs (composeList [A.c.tor, q]).τ (Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback A.F.X A.F.π R)) := by
      apply hCoeffSpanProperties.word_keeps _ (S := Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback A.F.X A.F.π R)) ⟨R.zero_mem, 1, by simpa using zero_mem_spanIn R _⟩
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h | h <;> rw [h]
      · apply hKeep.krad _ hkt hπR
        intro f hf d
        rw [hps] at hf ⊢
        exact subset_rad (idealSheaf_apply_subset hVar hCoherentIdealProperties hX hπ hRX) (hkπt f hf d)
      · apply hKeep.krad _ hkq hπR
        intro f hf d
        have h2 := A.c.πst m hm R hRX q hq f hf d
        exact mem_radical_of_mem_integralClosure hπR (hkq f (hπR hf) d) h2
    intro f hf d
    rw [hτ]; exact hk f (subset_rad hπR hf) d
  have hunit := A.c.unit m hm R hRX q hq hqTu
  obtain ⟨τ₀, hτ₀m, hτ₀T, -⟩ := (hTay A.K (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R hRpt C).1 1
  have hST := hSubmTay (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R C τ₀ hRpt hπR hne hτ₀m hτ₀T (composeList [A.c.tor, q]) τ hτ hτm hkR hbd
  obtain ⟨⟨g', hg'nc, hg'⟩, hIgen⟩ := hST.2.2 hunit
  have hξs : ξ ∈ Desingularization.LogRegularModels.spec R := (hVar.gen hX hRX).mpr ⟨hξ, hRξ⟩
  have hξL : IsLocalSubalgebra ξ := (hBase.spec_iff.mp hξs).1
  have hclR : closureIdeal ξ R ⊆ R := fun f hf => hf.1
  have h0cl : (0 : A.K) ∈ closureIdeal ξ R := ⟨R.zero_mem, fun _ => ⟨ξ.zero_mem, fun h => h.2.1 rfl⟩⟩
  have hclspan : Desingularization.LogRegularModels.spanIn R (closureIdeal ξ R) = closureIdeal ξ R := by
    apply Set.Subset.antisymm
    · apply spanIn_subset_of_add_mul_mem (fun x hx => hx) h0cl
      · rintro x ⟨hxR, hx⟩ y ⟨hyR, hy⟩
        refine ⟨R.add_mem hxR hyR, fun h => ?_⟩
        rw [← hBase.nonU_add hξL]; exact add_mem_spanIn (mem_spanIn_of_mem ξ (hx h)) (mem_spanIn_of_mem ξ (hy h))
      · rintro r hr x ⟨hxR, hx⟩
        refine ⟨R.mul_mem hr hxR, fun h => ?_⟩
        rw [← hBase.nonU_add hξL]; exact mul_mem_spanIn (hRξ hr) (mem_spanIn_of_mem ξ (hx h))
    · exact fun x hx => mem_spanIn_of_mem R hx
  have hkcl : PreservesCoeffs τ (closureIdeal ξ R) := preservesCoeffs_congr hτ (hCoeffSpanProperties.word_keeps _ h0cl (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h <;> rw [h]
    exacts [hS R hRX _ (Or.inl rfl), hS R hRX _ (Or.inr ⟨m, hm, hq⟩)]))
  have hmono := hIgen (closureIdeal ξ R) hclR hclspan hkcl
  have hgen : Desingularization.LogRegularModels.nonUnits ξ = Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.nonUnits ξ ∩ Set.range fun i => (C.e i : A.K)) :=
    nonUnits_eq_spanIn_boundaryCoords hBase hSncLogCoordProperties C hE hC hξs (MM := Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R) (fun m hm => hm) (by
      intro x hx; have h2 := hx; rw [hmono] at h2; exact h2)
  have hπg : Desingularization.LogRegularModels.pullback A.F.X A.F.π R ⊆ Desingularization.LogRegularModels.radical R {g} := by
    have := hφ.1.1.2.2 R hRX; rw [hg, rad_spanIn] at this; exact this
  have hMono : ∀ i, (C.e i : A.K) ∈ Desingularization.LogRegularModels.monomials A.F.π R := by
    intro i
    have he := boundaryCoord_mem_monomials hSncLogCoordProperties C hE hC hπR i
    exact ⟨he.1, he.2.1, by rw [← hps]; exact he.2.2⟩
  have hlast : ∀ i, Desingularization.LogRegularModels.IsUnitIn ξ (C.e i : A.K) → ∀ ξ' ∈ Desingularization.LogRegularModels.spec R, ξ' ≤ ξ → ¬ Desingularization.LogRegularModels.IsUnitIn ξ' (C.e i : A.K) → ¬ Desingularization.LogRegularModels.IsUnitIn ξ' g :=
    fun i => not_isUnitIn_of_not_isUnitIn_monomial hVar hCoherentIdealProperties hCB hX A.F.π φ hπ hφI hξ hρ hcut hRX hgφ (hMono i)
  obtain ⟨hclE, hnorm, ⟨C', hC'⟩, -⟩ :=
    hTS ξ R ρ (Desingularization.LogRegularModels.pullback A.F.X A.F.π R) C ⟨g, hgξ⟩ hE hξs hρ hC hgen hgR hgu hπg hlast
  have hres := hRB A.space ξ ρ hX hξ hρ
  have hR'eq : R' = residueImage ρ R := ((hres.2.2.1 R hRX hRξ).2.2.2.1 hnorm R').mp ⟨hR', hRX, hRξ, hdom⟩
  subst hR'eq
  have hL' : IsLocalSubalgebra (residueImage ρ R) := isLocalSubalgebra_of_mem_restrictSpace hBase hR'
  have hresI : restrictIdeal A.space ρ φ (residueImage ρ R) = Desingularization.LogRegularModels.spanIn (residueImage ρ R) (residueImageSet ρ (φ R)) :=
    hres.2.2.2.2.1 φ (residueImage ρ R) R hL' ⟨hRX, hRξ, hdom⟩
  set gg : ξ := ⟨g, hgξ⟩ with hggdef
  have hρg : ρ gg ∈ residueImage ρ R := apply_mem_residueImage ρ gg hgR
  have hπ'eq : restrictIdeal A.space ρ φ (residueImage ρ R) = Desingularization.LogRegularModels.spanIn (residueImage ρ R) {ρ gg} := by
    rw [hresI]; apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn; rintro z ⟨f, hf, rfl⟩; rw [hg] at hf
      obtain ⟨h, hh, he⟩ := mem_spanIn_singleton_iff.mp hf
      have : f = ⟨h, hRξ hh⟩ * gg := Subtype.ext he
      rw [this, map_mul]; exact mul_mem_spanIn (apply_mem_residueImage ρ _ hh) (mem_spanIn_of_mem _ rfl)
    · apply spanIn_mono; rintro z rfl; exact ⟨gg, hgφ, rfl⟩
  have hR'pt : IsPoint (residueImage ρ R) := by
    obtain ⟨O, hO, hRO, hOX⟩ := hVar.pt hX hRX
    have hOR : O ≤ R := (hBase.spec_iff.mp hRO).2.1
    obtain ⟨-, hN, hNiff, -⟩ := hres.2.2.2.1 O hO hOX (hOR.trans hRξ)
    exact ⟨_, hN, (hNiff _).mpr ⟨hR', R, hRO, hRX, hRξ, hdom⟩⟩
  have hgood : Desingularization.LogRegularModels.IsLogRegular (restrictIdeal A.space ρ φ) (residueImage ρ R) := ⟨logCoordOfRadicalEq C' (by rw [hπ'eq, rad_spanIn])⟩
  have hπ'R : restrictIdeal A.space ρ φ (residueImage ρ R) ⊆ residueImage ρ R := by
    rw [hπ'eq]; exact spanIn_subset (by rintro z rfl; exact hρg)
  have hne' : ∃ f ∈ restrictIdeal A.space ρ φ (residueImage ρ R), f ≠ 0 :=
    ⟨ρ gg, by rw [hπ'eq]; exact mem_spanIn_of_mem _ rfl, apply_ne_zero_of_isUnitIn hρ hgu⟩
  obtain ⟨τ', hτ', hτ'm⟩ := hCoeffSpanProperties.word_hom [t', q']
  have hkt' := (hIndF.res ξ ρ A.c.tor t' R hRξ ht hkt htT).2
  have hkq' := (hIndF.res ξ ρ q q' R hRξ hq' hkq hqT).2
  have hkR' : PreservesCoeffs τ' (residueImage ρ R) := preservesCoeffs_congr hτ' (hCoeffSpanProperties.word_keeps _ (residueImage ρ R).zero_mem (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h <;> rw [h]
    exacts [hkt', hkq']))
  have hkφt : PreservesCoeffs A.c.tor.τ (φ R) := (hTor.invIdl_iff A.c.isTor hinv hφI).mp hφ.1.1.2.1 R hRX
  have hiclφ : Desingularization.LogRegularModels.integralClosureIdeal R (φ R) = φ R := by rw [hg, hIcl.span.2.1, hIcl.princ hRN]
  have hkφq : PreservesCoeffs q.τ (φ R) := fun f hf d => by rw [← hiclφ]; exact hφ.1.2 m hm R hRX q hq f hf d
  have hkφ : PreservesCoeffs (composeList [A.c.tor, q]).τ (φ R) := hCoeffSpanProperties.word_keeps _ (by rw [hg]; exact zero_mem_spanIn _ _) (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h <;> rw [h]
    exacts [hkφt, hkφq])
  obtain ⟨h₁, h₂, H⟩ := induces_composeList_pair ht hq'
  have hbd' : ∀ f ∈ restrictIdeal A.space ρ φ (residueImage ρ R), HasCoeffsIn (Desingularization.LogRegularModels.radical (residueImage ρ R) (restrictIdeal A.space ρ φ (residueImage ρ R))) (τ' f) := by
    have hsp : ∀ f ∈ Desingularization.LogRegularModels.spanIn (residueImage ρ R) {ρ gg}, HasCoeffsIn (Desingularization.LogRegularModels.spanIn (residueImage ρ R) {ρ gg}) (τ' f) := by
      apply hKeep.kspan τ' hkR'
      rintro f rfl d
      obtain ⟨hf, e⟩ := H gg d
      rw [hτ', e]
      have hmem := hkφ g hgφ (Finsupp.equivMapDomain (wordVarEquiv h₁ h₂) d)
      rw [hg] at hmem
      obtain ⟨h, hh, he⟩ := mem_spanIn_singleton_iff.mp hmem
      have : (⟨_, hf⟩ : ξ) = ⟨h, hRξ hh⟩ * gg := Subtype.ext he
      rw [this, map_mul]; exact mul_mem_spanIn (apply_mem_residueImage ρ _ hh) (mem_spanIn_of_mem _ rfl)
    intro f hf d
    rw [hπ'eq] at hf
    rw [hπ'eq, rad_spanIn]
    exact spanIn_subset_rad_self (by rintro z rfl; exact hρg) (hsp f hf d)
  have hmemC := hSncLogCoordProperties.mem C hE hC
  have hmemR : (∀ i, (C.e i : A.K) ∈ R) ∧ (∀ l, C.y l ∈ R) ∧ ∀ l, C.W l ∈ R :=
    ⟨fun i => (hmemC.1 i).1, fun l => (hmemC.2.1 l).1, hmemC.2.2.1⟩
  have hfin := (composeList [A.c.tor, q]).fin
  have : Fintype (composeList [A.c.tor, q]).σ := Fintype.ofFinite _
  have hrow : ∀ n, HasCoeffsIn R (logJacobianRows C (composeList [A.c.tor, q]).τ n) := by
    rintro (i | i | i)
    · have he := boundaryCoord_mem_monomials hSncLogCoordProperties C hE hC hπR i
      obtain ⟨u, hu, -, hτu⟩ := hKeep.kmono τ hτm hRpt hkR hπR hne hbd he.1 he.2.1 he.2.2
      have : logJacobianRows C (composeList [A.c.tor, q]).τ (Sum.inl i) = u := by
        simp only [logJacobianRows, Sum.elim_inl]
        rw [← hτ, hτu, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (C.e i).ne_zero, map_one, one_mul]
      rw [this]; exact hu
    · simp only [logJacobianRows, Sum.elim_inr, Sum.elim_inl]; rw [← hτ]; exact hkR _ (hmemR.2.1 i)
    · simp only [logJacobianRows, Sum.elim_inr]; rw [← hτ]; exact hkR _ (hmemR.2.2 i)
  obtain ⟨a, ha⟩ := exists_isUnitIn_det_logJacobian_minor hBase hCoeffSpanProperties hRL C (composeList [A.c.tor, q]).τ τ₀ hτ₀T g' hg'nc
    (fun f => by rw [hg', hτ]) hrow (restrictedRowIndexToRow ξ C) (restrictedRowIndexToRow_injective ξ C)
  have hdd := isUnitIn_det_restrictedRows_residueImage hRξ ρ C hmemR (composeList [A.c.tor, q]).τ (composeList [t', q']).τ (wordVarEquiv h₁ h₂) H hrow a ha
  have htr := trdeg_eq_of_isResidueMap hBase hSncLogCoordProperties C hE hC hξs hclE ρ hρ
  have hone : (1 : K') ∈ Desingularization.LogRegularModels.monomials (restrictIdeal A.space ρ φ) (residueImage ρ R) :=
    ⟨(residueImage ρ R).one_mem, one_ne_zero, by rw [rad_singleton_one]; exact hπ'R⟩
  refine hSubm (restrictIdeal A.space ρ φ) (residueImage ρ R) (composeList [t', q']) τ' (restrictedCoords ρ C) (restrictedIsBoundary ξ C) (fun l => (wordVarEquiv h₁ h₂).symm (a l))
    hR'pt hgood hπ'R hne' hτ' hτ'm hkR' hbd' ?_ ?_ ?_
  · rw [htr, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      add_assoc]
  · rintro (⟨j, hj⟩ | j | j)
    · have hε : restrictedIsBoundary ξ C (Sum.inl ⟨j, hj⟩) = true := rfl
      rw [if_pos hε]
      have hx : restrictedCoords ρ C (Sum.inl ⟨j, hj⟩) = ρ ⟨C.e j, hRξ (hmemR.1 j)⟩ := extendByZero_coe ρ ⟨_, _⟩
      refine ⟨restrictedCoords ρ C (Sum.inl ⟨j, hj⟩), ?_, 1, hone, (div_one _).symm⟩
      rw [hx]
      exact apply_mem_monomials_restrictIdeal hBase hVar hCoherentIdealProperties hCB hRB hX A.F.π φ hπ hφI hξ hρ hcut hR' ⟨hRX, hRξ, hdom⟩ (hφ.2 R hRX)
        ⟨C.e j, hRξ (hmemR.1 j)⟩ (hMono j) (apply_ne_zero_of_isUnitIn hρ hj)
    · have hε : restrictedIsBoundary ξ C (Sum.inr (Sum.inl j)) = false := rfl
      rw [if_neg (by rw [hε]; exact Bool.false_ne_true)]
      have hx : restrictedCoords ρ C (Sum.inr (Sum.inl j)) = ρ ⟨C.y j, hRξ (hmemR.2.1 j)⟩ := extendByZero_coe ρ ⟨_, _⟩
      rw [hx]; exact apply_mem_residueImage ρ _ (hmemR.2.1 j)
    · have hε : restrictedIsBoundary ξ C (Sum.inr (Sum.inr j)) = false := rfl
      rw [if_neg (by rw [hε]; exact Bool.false_ne_true)]
      have hx : restrictedCoords ρ C (Sum.inr (Sum.inr j)) = ρ ⟨C.W j, hRξ (hmemR.2.2 j)⟩ := extendByZero_coe ρ ⟨_, _⟩
      rw [hx]; exact apply_mem_residueImage ρ _ (hmemR.2.2 j)
  · simpa only [hτ'] using hdd

end Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition
