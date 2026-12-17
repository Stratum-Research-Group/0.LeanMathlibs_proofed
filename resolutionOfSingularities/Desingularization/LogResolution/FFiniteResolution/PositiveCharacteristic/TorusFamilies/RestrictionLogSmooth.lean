import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BaseUnitsMonomials
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.EssentiallyFiniteTypePoints
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResidueImageRational
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem logSmooth_and_rationalAt_restrict_of_isUnit (hBase : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hIcl : IntegralClosureProperties k) (hPowerSeriesMapProperties : PowerSeriesMapProperties k) (hKeep : PreservationProperties k)
    (hTor : TorusPresentationProperties k) (hChF : ChainProperties k) (hSubm : LogSubmersiveOfLogJacobianUnit k) (hSubmTay : TaylorSubstitutionOfLogSubmersive k) (hIndF : InducedPresentationProperties k) (hTay : LogCharts.TaylorMapExistsUniqueAtPoint k)
    (hCB : TransverseCutProperties k) (hTS : SncOfTraceOnStratum k) (hRegularParameterProperties : RegularParameterProperties k) (hRB : ClosureNormalizationProperties k)
    (A : LocalizedFrame k) (ξ : Subalgebra k A.K) (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K')
    (φ : IdealSheaf k A.K) (r c : ℕ) (hξ : ξ ∈ A.space) (hρ : IsResidueMap ξ ρ) (hS : Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.IsStrictlyStable A.c (closureIdeal ξ)) (hφ : IsStablePrincipal A φ)
    (h1 : (1 : A.K) ∈ φ ξ) (hcut : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c) (hU : IsSncWhereRadiusIsUnit A)
    (R' : Subalgebra k K') (hR' : R' ∈ restrictSpace A.space ρ) (R : Subalgebra k A.K) (hB : LiesOverInClosure A.space ρ R' R)
    (m : PresentationFamily A.F.X) (hm : m ∈ A.c.M) (q : LocalPresentation k A.K) (hq : q ∈ m.presentationsAt R) (t' q' : LocalPresentation k K')
    (ht : InducesPresentation ξ ρ A.c.tor t') (hq' : InducesPresentation ξ ρ q q') (hT : IsUnitIn R' q'.T) :
    IsLogSubmersive (restrictIdeal A.space ρ φ) R' (wordExpansion [t', q']) ∧ IsRationalAt (restrictIdeal A.space ρ φ) R' q'.τ := by
  classical
  have hX : IsNormalSeparatedVariety A.space := A.F.var
  have hinv : A.F.G.IsCoveredByGradedCharts A.space := A.F.inv
  have hπ : IsCoherentIdeal A.space A.F.π := A.F.idl
  obtain ⟨hRX, hRξ, hdom⟩ := hB
  have hφI : IsCoherentIdeal A.space φ := hφ.1.1.1
  obtain ⟨g, hg⟩ := hφ.2 R hRX
  have hgφ : g ∈ φ R := by rw [hg]; exact mem_spanIn_of_mem R rfl
  have hgR : g ∈ R := coherentIdeal_apply_subset hVar hIdealSheafProperties hX hφI hRX hgφ
  have hgξ : g ∈ ξ := hRξ hgR
  have hgu : IsUnitIn ξ g := by
    have h2 : (1 : A.K) ∈ spanIn ξ {g} := by
      rw [hIdealSheafProperties.gen hX hφI hRX hξ hRξ, hg] at h1
      exact spanIn_subset_spanIn (spanIn_mono_subalgebra hRξ _) h1
    obtain ⟨h, hh, he⟩ := mem_spanIn_singleton_iff.mp h2
    exact isUnitIn_of_mul_eq_one hgξ hh (by rw [he]; ring)
  have hMt : BallFamilies.IsMember A.c R A.c.tor := Or.inl rfl
  have hMq : BallFamilies.IsMember A.c R q := Or.inr ⟨m, hm, hq⟩
  obtain ⟨hkt, htT, -⟩ := hChF.mapsCoeffsInto_of_isMember A.c hX hinv hRX hMt
  obtain ⟨hkq, hqT, -⟩ := hChF.mapsCoeffsInto_of_isMember A.c hX hinv hRX hMq
  have hRpt : IsPoint R := isPoint_of_mem hVar hX hRX
  obtain ⟨hRL, hRN, -⟩ := hBase.pt hRpt
  have hqTu : IsUnitIn R q.T := by
    obtain ⟨-, -, ⟨hTξ, hT'⟩, -⟩ := hq'
    by_contra hn
    have h2 := mem_nonUnitsIn_residueImage hρ hRξ hRL ⟨q.T, hTξ⟩ ⟨hqT, hn⟩
    apply (hdom.2 h2).2; rw [← hT']; exact hT
  have hps : pullback A.F.X A.F.π R = A.F.π R := hIdealSheafProperties.pull_self hX hπ hRX
  have hsnc : IsSimpleNormalCrossingsAt (pullback A.F.X A.F.π) R := by unfold IsSimpleNormalCrossingsAt; rw [hps]; exact hU R hRX m hm q hq hqTu
  obtain ⟨C, hC⟩ := hsnc
  have hE : IsEssentiallyFiniteType R := isEssentiallyFiniteType_of_mem hVar hX hRX
  have hπR : pullback A.F.X A.F.π R ⊆ R := by rw [hps]; exact coherentIdeal_apply_subset hVar hIdealSheafProperties hX hπ hRX
  have hne : ∃ f ∈ pullback A.F.X A.F.π R, f ≠ 0 := by
    obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hTe⟩ := hIdealSheafProperties.at_pt (isOpenIn_self hVar hX) hπ hRX
    exact ⟨f, by rw [hps, hTe]; exact mem_spanIn_of_mem R hfT, hf0⟩
  obtain ⟨τ, hτ, hτm⟩ := hPowerSeriesMapProperties.word_hom [A.c.tor, q]
  have hkR : Preserves τ R := preserves_of_forall_eq hτ (hPowerSeriesMapProperties.word_keeps _ R.zero_mem (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h <;> rw [h]
    exacts [hkt, hkq]))
  have hkπt : Preserves A.c.tor.τ (A.F.π R) := (hTor.invIdl_iff A.c.isTor hinv hπ).mp A.F.πinv R hRX
  have hbd : ∀ f ∈ pullback A.F.X A.F.π R, HasCoeffsIn (radicalIn R (pullback A.F.X A.F.π R)) (τ f) := by
    have hk : Preserves (wordExpansion [A.c.tor, q]).τ (radicalIn R (pullback A.F.X A.F.π R)) := by
      apply hPowerSeriesMapProperties.word_keeps _ (S := radicalIn R (pullback A.F.X A.F.π R)) ⟨R.zero_mem, 1, by simpa using zero_mem_spanIn R _⟩
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h | h <;> rw [h]
      · apply hKeep.krad _ hkt hπR
        intro f hf d
        rw [hps] at hf ⊢
        exact subset_radicalIn (coherentIdeal_apply_subset hVar hIdealSheafProperties hX hπ hRX) (hkπt f hf d)
      · apply hKeep.krad _ hkq hπR
        intro f hf d
        have h2 := A.c.πst m hm R hRX q hq f hf d
        exact mem_radicalIn_of_mem_integralClosureIdeal hπR (hkq f (hπR hf) d) h2
    intro f hf d
    rw [hτ]; exact hk f (subset_radicalIn hπR hf) d
  have hunit := A.c.unit m hm R hRX q hq hqTu
  obtain ⟨τ₀, hτ₀m, hτ₀T, -⟩ := (hTay A.K (pullback A.F.X A.F.π) R hRpt C).1 1
  have hST := hSubmTay (pullback A.F.X A.F.π) R C τ₀ hRpt hπR hne hτ₀m hτ₀T (wordExpansion [A.c.tor, q]) τ hτ hτm hkR hbd
  obtain ⟨⟨g', hg'nc, hg'⟩, hIgen⟩ := hST.2.2 hunit
  have hξs : ξ ∈ spec R := (hVar.gen hX hRX).mpr ⟨hξ, hRξ⟩
  have hξL : IsLocalSubalgebra ξ := (hBase.spec_iff.mp hξs).1
  have hclR : closureIdeal ξ R ⊆ R := fun f hf => hf.1
  have h0cl : (0 : A.K) ∈ closureIdeal ξ R := ⟨R.zero_mem, fun _ => ⟨ξ.zero_mem, fun h => h.2.1 rfl⟩⟩
  have hclspan : spanIn R (closureIdeal ξ R) = closureIdeal ξ R := by
    apply Set.Subset.antisymm
    · apply spanIn_subset_of_add_mul_closed (fun x hx => hx) h0cl
      · rintro x ⟨hxR, hx⟩ y ⟨hyR, hy⟩
        refine ⟨R.add_mem hxR hyR, fun h => ?_⟩
        rw [← hBase.nonU_add hξL]; exact add_mem_spanIn (mem_spanIn_of_mem ξ (hx h)) (mem_spanIn_of_mem ξ (hy h))
      · rintro r hr x ⟨hxR, hx⟩
        refine ⟨R.mul_mem hr hxR, fun h => ?_⟩
        rw [← hBase.nonU_add hξL]; exact mul_mem_spanIn (hRξ hr) (mem_spanIn_of_mem ξ (hx h))
    · exact fun x hx => mem_spanIn_of_mem R hx
  have hkcl : Preserves τ (closureIdeal ξ R) := preserves_of_forall_eq hτ (hPowerSeriesMapProperties.word_keeps _ h0cl (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h <;> rw [h]
    exacts [hS R hRX _ (Or.inl rfl), hS R hRX _ (Or.inr ⟨m, hm, hq⟩)]))
  have hmono := hIgen (closureIdeal ξ R) hclR hclspan hkcl
  have hgen : nonUnitsIn ξ = spanIn ξ (nonUnitsIn ξ ∩ Set.range fun i => (C.e i : A.K)) :=
    nonUnitsIn_eq_spanIn_baseUnits hBase hRegularParameterProperties C hE hC hξs (MM := monomials (pullback A.F.X A.F.π) R) (fun m hm => hm) (by
      intro x hx; have h2 := hx; rw [hmono] at h2; exact h2)
  have hπg : pullback A.F.X A.F.π R ⊆ radicalIn R {g} := by
    have := hφ.1.1.2.2 R hRX; rw [hg, radicalIn_spanIn] at this; exact this
  have hMono : ∀ i, (C.e i : A.K) ∈ monomials A.F.π R := by
    intro i
    have he := baseUnits_mem_monomials hRegularParameterProperties C hE hC hπR i
    exact ⟨he.1, he.2.1, by rw [← hps]; exact he.2.2⟩
  have hlast : ∀ i, IsUnitIn ξ (C.e i : A.K) → ∀ ξ' ∈ spec R, ξ' ≤ ξ → ¬ IsUnitIn ξ' (C.e i : A.K) → ¬ IsUnitIn ξ' g :=
    fun i => not_isUnitIn_of_not_isUnitIn_monomial hVar hIdealSheafProperties hCB hX A.F.π φ hπ hφI hξ hρ hcut hRX hgφ (hMono i)
  obtain ⟨hclE, hnorm, ⟨C', hC'⟩, hmonT⟩ :=
    hTS ξ R ρ (pullback A.F.X A.F.π R) C ⟨g, hgξ⟩ hE hξs hρ hC hgen hgR hgu hπg hlast
  have hres := hRB A.space ξ ρ hX hξ hρ
  have hR'eq : R' = residueImage ρ R := ((hres.2.2.1 R hRX hRξ).2.2.2.1 hnorm R').mp ⟨hR', hRX, hRξ, hdom⟩
  subst hR'eq
  have hL' : IsLocalSubalgebra (residueImage ρ R) := isLocalSubalgebra_of_mem_restrictSpace hBase hR'
  have hresI : restrictIdeal A.space ρ φ (residueImage ρ R) = spanIn (residueImage ρ R) (residueImageSet ρ (φ R)) :=
    hres.2.2.2.2.1 φ (residueImage ρ R) R hL' ⟨hRX, hRξ, hdom⟩
  set gg : ξ := ⟨g, hgξ⟩ with hggdef
  have hρg : ρ gg ∈ residueImage ρ R := residueMap_mem_residueImage ρ gg hgR
  have hπ'eq : restrictIdeal A.space ρ φ (residueImage ρ R) = spanIn (residueImage ρ R) {ρ gg} := by
    rw [hresI]; apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn; rintro z ⟨f, hf, rfl⟩; rw [hg] at hf
      obtain ⟨h, hh, he⟩ := mem_spanIn_singleton_iff.mp hf
      have : f = ⟨h, hRξ hh⟩ * gg := Subtype.ext he
      rw [this, map_mul]; exact mul_mem_spanIn (residueMap_mem_residueImage ρ _ hh) (mem_spanIn_of_mem _ rfl)
    · apply spanIn_mono; rintro z rfl; exact ⟨gg, hgφ, rfl⟩
  have hR'pt : IsPoint (residueImage ρ R) := by
    obtain ⟨O, hO, hRO, hOX⟩ := hVar.pt hX hRX
    have hOR : O ≤ R := (hBase.spec_iff.mp hRO).2.1
    obtain ⟨-, hN, hNiff, -⟩ := hres.2.2.2.1 O hO hOX (hOR.trans hRξ)
    exact ⟨_, hN, (hNiff _).mpr ⟨hR', R, hRO, hRX, hRξ, hdom⟩⟩
  have hgood : IsLogRegular (restrictIdeal A.space ρ φ) (residueImage ρ R) := ⟨logCoordOfRadEq C' (by rw [hπ'eq, radicalIn_spanIn])⟩
  have hπ'R : restrictIdeal A.space ρ φ (residueImage ρ R) ⊆ residueImage ρ R := by
    rw [hπ'eq]; exact spanIn_subset_of_subset (by rintro z rfl; exact hρg)
  have hne' : ∃ f ∈ restrictIdeal A.space ρ φ (residueImage ρ R), f ≠ 0 :=
    ⟨ρ gg, by rw [hπ'eq]; exact mem_spanIn_of_mem _ rfl, residueMap_ne_zero_of_isUnitIn hρ hgu⟩
  obtain ⟨τ', hτ', hτ'm⟩ := hPowerSeriesMapProperties.word_hom [t', q']
  have hkt' := (hIndF.res ξ ρ A.c.tor t' R hRξ ht hkt htT).2
  have hkq' := (hIndF.res ξ ρ q q' R hRξ hq' hkq hqT).2
  have hkR' : Preserves τ' (residueImage ρ R) := preserves_of_forall_eq hτ' (hPowerSeriesMapProperties.word_keeps _ (residueImage ρ R).zero_mem (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h <;> rw [h]
    exacts [hkt', hkq']))
  have hkφt : Preserves A.c.tor.τ (φ R) := (hTor.invIdl_iff A.c.isTor hinv hφI).mp hφ.1.1.2.1 R hRX
  have hiclφ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (φ R) = φ R := by rw [hg, hIcl.span.2.1, hIcl.princ hRN]
  have hkφq : Preserves q.τ (φ R) := fun f hf d => by rw [← hiclφ]; exact hφ.1.2 m hm R hRX q hq f hf d
  have hkφ : Preserves (wordExpansion [A.c.tor, q]).τ (φ R) := hPowerSeriesMapProperties.word_keeps _ (by rw [hg]; exact zero_mem_spanIn _ _) (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h <;> rw [h]
    exacts [hkφt, hkφq])
  obtain ⟨h₁, h₂, H⟩ := exists_coeff_wordExpansion_residueMap ht hq'
  have hbd' : ∀ f ∈ restrictIdeal A.space ρ φ (residueImage ρ R), HasCoeffsIn (radicalIn (residueImage ρ R) (restrictIdeal A.space ρ φ (residueImage ρ R))) (τ' f) := by
    have hsp : ∀ f ∈ spanIn (residueImage ρ R) {ρ gg}, HasCoeffsIn (spanIn (residueImage ρ R) {ρ gg}) (τ' f) := by
      apply hKeep.kspan τ' hkR'
      rintro f rfl d
      obtain ⟨hf, e⟩ := H gg d
      rw [hτ', e]
      have hmem := hkφ g hgφ (Finsupp.equivMapDomain (wordVarEquiv h₁ h₂) d)
      rw [hg] at hmem
      obtain ⟨h, hh, he⟩ := mem_spanIn_singleton_iff.mp hmem
      have : (⟨_, hf⟩ : ξ) = ⟨h, hRξ hh⟩ * gg := Subtype.ext he
      rw [this, map_mul]; exact mul_mem_spanIn (residueMap_mem_residueImage ρ _ hh) (mem_spanIn_of_mem _ rfl)
    intro f hf d
    rw [hπ'eq] at hf
    rw [hπ'eq, radicalIn_spanIn]
    exact spanIn_subset_radicalIn_self (by rintro z rfl; exact hρg) (hsp f hf d)
  have hmemC := hRegularParameterProperties.mem C hE hC
  have hmemR : (∀ i, (C.e i : A.K) ∈ R) ∧ (∀ l, C.y l ∈ R) ∧ ∀ l, C.W l ∈ R :=
    ⟨fun i => (hmemC.1 i).1, fun l => (hmemC.2.1 l).1, hmemC.2.2.1⟩
  have hfin := (wordExpansion [A.c.tor, q]).fin
  have : Fintype (wordExpansion [A.c.tor, q]).σ := Fintype.ofFinite _
  have hrow : ∀ n, HasCoeffsIn R (logJacobianRows C (wordExpansion [A.c.tor, q]).τ n) := by
    rintro (i | i | i)
    · have he := baseUnits_mem_monomials hRegularParameterProperties C hE hC hπR i
      obtain ⟨u, hu, -, hτu⟩ := hKeep.kmono τ hτm hRpt hkR hπR hne hbd he.1 he.2.1 he.2.2
      have : logJacobianRows C (wordExpansion [A.c.tor, q]).τ (Sum.inl i) = u := by
        simp only [logJacobianRows, Sum.elim_inl]
        rw [← hτ, hτu, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (C.e i).ne_zero, map_one, one_mul]
      rw [this]; exact hu
    · simp only [logJacobianRows, Sum.elim_inr, Sum.elim_inl]; rw [← hτ]; exact hkR _ (hmemR.2.1 i)
    · simp only [logJacobianRows, Sum.elim_inr]; rw [← hτ]; exact hkR _ (hmemR.2.2 i)
  obtain ⟨a, ha⟩ := exists_isUnitIn_det_logJacobianRows hBase hPowerSeriesMapProperties hRL C (wordExpansion [A.c.tor, q]).τ τ₀ hτ₀T g' hg'nc
    (fun f => by rw [hg', hτ]) hrow (restrictedRowInclusion ξ C) (restrictedRowInclusion_injective ξ C)
  have hdd := isUnitIn_residueImage_det_restrictedRows hRξ ρ C hmemR (wordExpansion [A.c.tor, q]).τ (wordExpansion [t', q']).τ (wordVarEquiv h₁ h₂) H hrow a ha
  haveI := Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.essFiniteType_of_isPoint hBase hRpt
  haveI := Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.essFiniteType_of_isPoint hBase hR'pt
  have htr := hasPDegree_residue_of_closureIdeal_eq hBase hRegularParameterProperties C hE hC hξs hclE ρ hρ
  have hone : (1 : K') ∈ monomials (restrictIdeal A.space ρ φ) (residueImage ρ R) :=
    ⟨(residueImage ρ R).one_mem, one_ne_zero, by rw [radicalIn_singleton_one]; exact hπ'R⟩
  have hmon : ∀ m' ∈ monomials (restrictIdeal A.space ρ φ) (residueImage ρ R), ∃ m₀ : ξ, (m₀ : A.K) ∈ monomials (pullback A.F.X A.F.π) R ∧ ρ m₀ = m' := by
    intro m' hm'
    have hm'' : m' ∈ monomials (fun _ => {ρ gg}) (residueImage ρ R) := by
      refine ⟨hm'.1, hm'.2.1, fun x hx => ?_⟩
      rw [Set.mem_singleton_iff.1 hx]
      apply hm'.2.2
      rw [hπ'eq]; exact mem_spanIn_of_mem _ rfl
    obtain ⟨m₀, hmR, hm0, hmπ, hρm⟩ := hmonT m' hm''
    exact ⟨m₀, ⟨hmR, hm0, hmπ⟩, hρm⟩
  have hrat' : IsRationalAt (restrictIdeal A.space ρ φ) (residueImage ρ R) q'.τ :=
    isRationalAt_residueImage hρ hRξ hq' (A.c.rat m hm R hRX q hq hqTu) hmon
  refine ⟨hSubm (restrictIdeal A.space ρ φ) (residueImage ρ R) (wordExpansion [t', q']) τ' (restrictedCoords ρ C) (restrictedRowIsBoundary ξ C) (fun l => (wordVarEquiv h₁ h₂).symm (a l))
    hR'pt hgood hπ'R hne' hτ' hτ'm hkR' hbd' ?_ ?_ ?_, hrat'⟩
  · convert htr using 2
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      add_assoc]
  · rintro (⟨j, hj⟩ | j | j)
    · have hε : restrictedRowIsBoundary ξ C (Sum.inl ⟨j, hj⟩) = true := rfl
      rw [if_pos hε]
      have hx : restrictedCoords ρ C (Sum.inl ⟨j, hj⟩) = ρ ⟨C.e j, hRξ (hmemR.1 j)⟩ := extendByZero_coe ρ ⟨_, _⟩
      refine ⟨restrictedCoords ρ C (Sum.inl ⟨j, hj⟩), ?_, 1, hone, (div_one _).symm⟩
      rw [hx]
      exact residueMap_mem_monomials_restrictIdeal hBase hVar hIdealSheafProperties hCB hRB hX A.F.π φ hπ hφI hξ hρ hcut hR' ⟨hRX, hRξ, hdom⟩ (hφ.2 R hRX)
        ⟨C.e j, hRξ (hmemR.1 j)⟩ (hMono j) (residueMap_ne_zero_of_isUnitIn hρ hj)
    · have hε : restrictedRowIsBoundary ξ C (Sum.inr (Sum.inl j)) = false := rfl
      rw [if_neg (by rw [hε]; exact Bool.false_ne_true)]
      have hx : restrictedCoords ρ C (Sum.inr (Sum.inl j)) = ρ ⟨C.y j, hRξ (hmemR.2.1 j)⟩ := extendByZero_coe ρ ⟨_, _⟩
      rw [hx]; exact residueMap_mem_residueImage ρ _ (hmemR.2.1 j)
    · have hε : restrictedRowIsBoundary ξ C (Sum.inr (Sum.inr j)) = false := rfl
      rw [if_neg (by rw [hε]; exact Bool.false_ne_true)]
      have hx : restrictedCoords ρ C (Sum.inr (Sum.inr j)) = ρ ⟨C.W j, hRξ (hmemR.2.2 j)⟩ := extendByZero_coe ρ ⟨_, _⟩
      rw [hx]; exact residueMap_mem_residueImage ρ _ (hmemR.2.2 j)
  · simpa only [hτ'] using hdd

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit
