import Foliation.Curves.Local.ThickTowers.FixedSplittingStandingFacts
import Foliation.Curves.Local.ThickTowers.SplittingChartExistence

namespace Foliation.Curves.Local.ThickTowers

open Derivations

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [CharZero Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem existsChartEtaLtCentresInKh (hF : F.IsMonomialFrame) (hD1 : ValueGroupAndRankBounds K F) (hB : TowerFieldsBasicFacts K F) (hL3 : BreadthNotAttainedAndApproximation K F)
    (hL8 : ExistsChartWithRequirements K F) : ExistsChartEtaLtCentresInKh K F :=
  fun _ hT hTK _ hε => exists_chart_eta_lt_centre_mem_kh hF hD1 hB hL3 hL8 hT hTK hε

section Conj
variable {σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K}

theorem symm_mem_decompositionGroup (hσ : σ ∈ decompositionGroup K) : σ.symm ∈ decompositionGroup K := by
  refine ⟨fun a ha => ?_, fun a => ?_⟩
  · have h1 : σ a = a := hσ.1 a ha
    calc σ.symm a = σ.symm (σ a) := by rw [h1]
      _ = a := σ.symm_apply_apply a
  · have := hσ.2 (σ.symm a)
    rw [σ.apply_symm_apply] at this
    exact this.symm

noncomputable def restrictStable (σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K) (L : IntermediateField k Ω) (hle : L ≤ algClosureInCompletion K)
    (hs : ∀ a : algClosureInCompletion K, (a : Ω) ∈ L → ((σ a : algClosureInCompletion K) : Ω) ∈ L)
    (hs' : ∀ a : algClosureInCompletion K, (a : Ω) ∈ L → ((σ.symm a : algClosureInCompletion K) : Ω) ∈ L) : L ≃ₐ[k] L where
  toFun a := ⟨σ ⟨a, hle a.2⟩, hs _ a.2⟩
  invFun a := ⟨σ.symm ⟨a, hle a.2⟩, hs' _ a.2⟩
  left_inv a := by
    apply Subtype.ext
    show ((σ.symm ⟨((σ ⟨a, hle a.2⟩ : algClosureInCompletion K) : Ω), _⟩ : algClosureInCompletion K) : Ω) = a
    rw [show (⟨((σ ⟨a, hle a.2⟩ : algClosureInCompletion K) : Ω), hle (hs _ a.2)⟩ : algClosureInCompletion K) = σ ⟨a, hle a.2⟩ from rfl,
      σ.symm_apply_apply]
  right_inv a := by
    apply Subtype.ext
    show ((σ ⟨((σ.symm ⟨a, hle a.2⟩ : algClosureInCompletion K) : Ω), _⟩ : algClosureInCompletion K) : Ω) = a
    rw [show (⟨((σ.symm ⟨a, hle a.2⟩ : algClosureInCompletion K) : Ω), hle (hs' _ a.2)⟩ : algClosureInCompletion K) = σ.symm ⟨a, hle a.2⟩
      from rfl, σ.apply_symm_apply]
  map_mul' a b := by
    apply Subtype.ext
    show ((σ ⟨((a * b : L) : Ω), _⟩ : algClosureInCompletion K) : Ω) = ((σ ⟨a, _⟩ : algClosureInCompletion K) : Ω) * ((σ ⟨b, _⟩ : algClosureInCompletion K) : Ω)
    rw [show (⟨((a * b : L) : Ω), hle (a * b).2⟩ : algClosureInCompletion K) = ⟨a, hle a.2⟩ * ⟨b, hle b.2⟩ from rfl,
      map_mul]
    rfl
  map_add' a b := by
    apply Subtype.ext
    show ((σ ⟨((a + b : L) : Ω), _⟩ : algClosureInCompletion K) : Ω) = ((σ ⟨a, _⟩ : algClosureInCompletion K) : Ω) + ((σ ⟨b, _⟩ : algClosureInCompletion K) : Ω)
    rw [show (⟨((a + b : L) : Ω), hle (a + b).2⟩ : algClosureInCompletion K) = ⟨a, hle a.2⟩ + ⟨b, hle b.2⟩ from rfl,
      map_add]
    rfl
  commutes' r := by
    apply Subtype.ext
    show ((σ ⟨algebraMap k Ω r, _⟩ : algClosureInCompletion K) : Ω) = algebraMap k Ω r
    rw [show (⟨algebraMap k Ω r, hle (L.algebraMap_mem r)⟩ : algClosureInCompletion K) = algebraMap k (algClosureInCompletion K) r from rfl,
      AlgEquiv.commutes]
    rfl

theorem restrictStable_apply (L : IntermediateField k Ω) (hle : L ≤ algClosureInCompletion K) (hs) (hs') (a : L) :
    ((restrictStable σ L hle hs hs' a : L) : Ω) = ((σ ⟨a, hle a.2⟩ : algClosureInCompletion K) : Ω) := rfl

theorem restrictStable_symm_apply (L : IntermediateField k Ω) (hle : L ≤ algClosureInCompletion K) (hs) (hs') (a : L) :
    (((restrictStable σ L hle hs hs').symm a : L) : Ω) = ((σ.symm ⟨a, hle a.2⟩ : algClosureInCompletion K) : Ω) := rfl

theorem derivation_eq_zero_of_pow_eq_one {A : Type*} [Field A] [CharZero A] [Algebra k A] (θ : Derivation k A A) {ζ : A}
    {n : ℕ} (hn : 0 < n) (hζ : ζ ^ n = 1) : θ ζ = 0 := by
  have h := θ.leibniz_pow ζ n
  rw [hζ, θ.map_one_eq_zero] at h
  have hζ0 : ζ ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at hζ; exact zero_ne_one hζ
  have hc : (n : A) * ζ ^ (n - 1) ≠ 0 := mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ hζ0)
  rw [nsmul_eq_mul, smul_eq_mul, ← mul_assoc] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hc

end Conj

section Conj2
variable (hF : F.IsMonomialFrame) (hL1 : MonomialExpansionFacts K F) (hB : TowerFieldsBasicFacts K F) {T : BlockTower Ω} (hT : T.IsBlockTower F)
  (hTK : ∀ p, T.elemAt p ∈ K) (c : TowerChart F T) (hc : c.IsTowerChart) (hKh : ∀ p, c.center p ∈ henselizationField K)
include hF hL1 hB hT hTK hc hKh

omit hF hL1 hTK hc hKh in
theorem LJ_le_Ka : T.stageField F T.numBlocks ≤ algClosureInCompletion K := (hB.2.2.2.1 T hT 0 T.numBlocks (Nat.zero_le _)).2

omit hL1 hc hKh in
theorem LJ_stable_of_mem_decompositionGroup {τ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K} (hτ : τ ∈ decompositionGroup K) :
    ∀ a : algClosureInCompletion K, (a : Ω) ∈ T.stageField F T.numBlocks → ((τ a : algClosureInCompletion K) : Ω) ∈ T.stageField F T.numBlocks := by
  intro a ha
  have hLE := L_eq_relAlgClosure_adjoin_blockElemsBelow (F := F) T T.numBlocks le_rfl
  have hEK : IntermediateField.adjoin k (Set.range F.valueCoord ∪ Set.range F.residueCoord ∪ blockElemsBelow T T.numBlocks) ≤ K := by
    rw [IntermediateField.adjoin_le_iff]
    rintro v ((⟨l, rfl⟩ | ⟨j, rfl⟩) | ⟨p, -, rfl⟩)
    · exact hF.valueCoord_mem l
    · exact hF.residueCoord_mem j
    · exact hTK p
  rw [hLE] at ha ⊢
  exact decompositionGroup_apply_mem_relAlgClosure hτ hEK ha

theorem decompositionGroup_coord_eq_rootOfUnity_mul {τ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K} (hτ : τ ∈ decompositionGroup K) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index)
    (he : c.coord e ∈ algClosureInCompletion K) :
    ∃ ζ : Ω, ζ ∈ T.stageField F T.numBlocks ∧ (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) ∧
      ((τ ⟨c.coord e, he⟩ : algClosureInCompletion K) : Ω) = ζ * c.coord e := by
  have hle := LJ_le_Ka hB hT
  have hcm : ∀ e, c.coord e ∈ T.stageField F T.numBlocks := fun e => chart_coord_mem_L c hT hc hB e
  have hst := LJ_stable_of_mem_decompositionGroup hF hB hT hTK hτ
  rcases e with l | j | p
  ·
    have hγ : c.toBaseChart.exponent l ∈ divisibleValueGroup K := hc.isBaseChart.exponent_mem l
    obtain ⟨ζ, hζn, hζ⟩ := (hL1.2.2.2.2.2 τ hτ).1 _ hγ ⟨c.coord (.inl l), he⟩ rfl
    have hx0 : c.coord (.inl l) ≠ 0 := hF.valuePow_ne_zero _ hγ
    have hζL : ζ ∈ T.stageField F T.numBlocks := by
      have h1 : ((τ ⟨c.coord (.inl l), he⟩ : algClosureInCompletion K) : Ω) ∈ T.stageField F T.numBlocks := hst _ (hcm (.inl l))
      rw [hζ] at h1
      have hx0' : F.valuePow (c.toBaseChart.exponent l) ≠ 0 := hF.valuePow_ne_zero _ hγ
      have h2 : ζ = ζ * F.valuePow (c.toBaseChart.exponent l) / c.coord (.inl l) := by
        rw [show c.coord (.inl l) = F.valuePow (c.toBaseChart.exponent l) from rfl]; field_simp
      rw [h2]; exact div_mem h1 (hcm _)
    exact ⟨ζ, hζL, hζn, hζ⟩
  ·
    refine ⟨1, one_mem _, ⟨1, Nat.one_pos, one_pow _⟩, ?_⟩
    rw [one_mul, (hL1.2.2.2.2.2 τ hτ).2.1 j ⟨c.coord (.inr (.inl j)), he⟩ rfl]
  ·
    have hρ : c.radius p ∈ divisibleValueGroup K := (hc.isBlockData p.1 p.2).2.1
    have hxK : F.valuePow (c.radius p) ∈ algClosureInCompletion K := hB.2.2.1 (hB.1 _ hρ)
    have hyK : T.elemAt p ∈ algClosureInCompletion K := K_le_Ka K (hTK p)
    obtain ⟨haK, hafix⟩ := hKh p
    obtain ⟨ζ, ⟨n, hn, hζn⟩, hζ⟩ := (hL1.2.2.2.2.2 τ hτ).1 _ hρ ⟨F.valuePow (c.radius p), hxK⟩ rfl
    have hx0 : F.valuePow (c.radius p) ≠ 0 := hF.valuePow_ne_zero _ hρ
    have hζ0 : ζ ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at hζn; exact zero_ne_one hζn
    have hdecomp : (⟨c.coord (.inr (.inr p)), he⟩ : algClosureInCompletion K) =
        (⟨T.elemAt p, hyK⟩ - ⟨c.center p, haK⟩) * (⟨F.valuePow (c.radius p), hxK⟩ : algClosureInCompletion K)⁻¹ := by
      apply Subtype.ext
      show c.normalizedCoord p = _
      unfold TowerChart.normalizedCoord
      push_cast
      rw [div_eq_mul_inv]
    have hy : τ ⟨T.elemAt p, hyK⟩ = ⟨T.elemAt p, hyK⟩ := hτ.1 _ (hTK p)
    have ha : τ ⟨c.center p, haK⟩ = ⟨c.center p, haK⟩ := hafix τ hτ
    have hval : ((τ ⟨c.coord (.inr (.inr p)), he⟩ : algClosureInCompletion K) : Ω) = ζ⁻¹ * c.coord (.inr (.inr p)) := by
      rw [hdecomp, map_mul, map_sub, map_inv₀, hy, ha]
      push_cast
      rw [hζ]
      show (T.elemAt p - c.center p) * (ζ * F.valuePow (c.radius p))⁻¹ = ζ⁻¹ * c.normalizedCoord p
      unfold TowerChart.normalizedCoord
      field_simp
    have hζL : ζ⁻¹ ∈ T.stageField F T.numBlocks := by
      have h1 : ζ ∈ T.stageField F T.numBlocks := by
        have h2 : ((τ ⟨F.valuePow (c.radius p), hxK⟩ : algClosureInCompletion K) : Ω) ∈ T.stageField F T.numBlocks :=
          hst _ ((hB.2.2.2.1 T hT 0 T.numBlocks (Nat.zero_le _)).1 (hB.1 _ hρ))
        rw [hζ] at h2
        have h3 : ζ = ζ * F.valuePow (c.radius p) / F.valuePow (c.radius p) := by field_simp
        rw [h3]
        exact div_mem h2 ((hB.2.2.2.1 T hT 0 T.numBlocks (Nat.zero_le _)).1 (hB.1 _ hρ))
      exact inv_mem h1
    exact ⟨ζ⁻¹, hζL, ⟨n, hn, by rw [inv_pow, hζn, inv_one]⟩, hval⟩

end Conj2

section Conj3
variable (hF : F.IsMonomialFrame) (hL1 : MonomialExpansionFacts K F) (hB : TowerFieldsBasicFacts K F) {T : BlockTower Ω} (hT : T.IsBlockTower F)
  (hTK : ∀ p, T.elemAt p ∈ K) (c : TowerChart F T) (hc : c.IsTowerChart) (hKh : ∀ p, c.center p ∈ henselizationField K)
  (hL10 : ChartDerivationLatticeBasis K F) {σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K} (hσ : σ ∈ decompositionGroup K)

noncomputable def galoisRestrictLJ : T.stageField F T.numBlocks ≃ₐ[k] T.stageField F T.numBlocks :=
  restrictStable σ _ (LJ_le_Ka hB hT) (LJ_stable_of_mem_decompositionGroup hF hB hT hTK hσ) (LJ_stable_of_mem_decompositionGroup hF hB hT hTK (symm_mem_decompositionGroup hσ))

theorem galoisRestrictLJ_apply (s : T.stageField F T.numBlocks) :
    ((galoisRestrictLJ hF hB hT hTK hσ s : T.stageField F T.numBlocks) : Ω) = ((σ ⟨s, LJ_le_Ka hB hT s.2⟩ : algClosureInCompletion K) : Ω) := rfl

theorem galoisRestrictLJ_symm_apply (s : T.stageField F T.numBlocks) :
    (((galoisRestrictLJ hF hB hT hTK hσ).symm s : T.stageField F T.numBlocks) : Ω) =
      ((σ.symm ⟨s, LJ_le_Ka hB hT s.2⟩ : algClosureInCompletion K) : Ω) := rfl

include hF hL1 hB hT hTK hc hKh hL10 hσ in

theorem exists_basisDerivation_conj (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) :
    ∃ μ : T.stageField F T.numBlocks, μ ≠ 0 ∧ ∀ s : T.stageField F T.numBlocks,
      galoisRestrictLJ hF hB hT hTK hσ (c.basisDerivation e s) = μ * c.basisDerivation e (galoisRestrictLJ hF hB hT hTK hσ s) := by
  set σL := galoisRestrictLJ hF hB hT hTK hσ with hσL
  have : CharZero (T.stageField F T.numBlocks) := (algebraMap (T.stageField F T.numBlocks) Ω).charZero
  obtain ⟨D', hD'⟩ := exists_derivation_transport_algEquiv σL (c.basisDerivation e)
  have hle := LJ_le_Ka hB hT
  have hcm : ∀ e', c.coord e' ∈ T.stageField F T.numBlocks := fun e' => chart_coord_mem_L c hT hc hB e'
  have hbasis := basisDerivation_isBasisDerivation c hc hL10 hT e

  have hD'coord : ∀ e' (s : T.stageField F T.numBlocks), (s : Ω) = c.coord e' →
      ∃ ζ : T.stageField F T.numBlocks, ζ ≠ 0 ∧ D' s = σL (ζ * c.basisDerivation e s) := by
    intro e' s hs
    obtain ⟨ζ, hζL, ⟨n, hn, hζn⟩, hζ⟩ := decompositionGroup_coord_eq_rootOfUnity_mul hF hL1 hB hT hTK c hc hKh (symm_mem_decompositionGroup hσ) e'
      (hle (hcm e'))
    have hζ0 : ζ ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at hζn; exact zero_ne_one hζn
    set ζL : T.stageField F T.numBlocks := ⟨ζ, hζL⟩
    have hsymm : σL.symm s = ζL * s := by
      apply Subtype.ext
      rw [hσL, galoisRestrictLJ_symm_apply]
      have : (⟨(s : Ω), hle s.2⟩ : algClosureInCompletion K) = ⟨c.coord e', hle (hcm e')⟩ := Subtype.ext hs
      rw [this, hζ]; simp [ζL, hs]
    have hζθ : c.basisDerivation e ζL = 0 :=
      derivation_eq_zero_of_pow_eq_one (c.basisDerivation e) hn (Subtype.ext (by simp [ζL, hζn]))
    refine ⟨ζL, fun h => hζ0 (congrArg Subtype.val h), ?_⟩
    have := hD' (σL.symm s)
    rw [AlgEquiv.apply_symm_apply] at this
    rw [this, hsymm, Derivation.leibniz, hζθ, smul_zero, add_zero, smul_eq_mul]

  set nrm : Ω := if e.isLeft then c.coord e else 1 with hnrm
  have hnrm0 : nrm ≠ 0 := by
    rcases e with l | j | p
    · simp only [hnrm, Sum.isLeft_inl, if_true]; exact hF.valuePow_ne_zero _ (hc.isBaseChart.exponent_mem l)
    · simp [hnrm]
    · simp [hnrm]
  set se : T.stageField F T.numBlocks := ⟨c.coord e, hcm e⟩
  have hse : ((c.basisDerivation e se : T.stageField F T.numBlocks) : Ω) = nrm := by rw [hbasis e se rfl, if_pos rfl]
  obtain ⟨ζe, hζe0, hζe⟩ := hD'coord e se rfl
  have hDse0 : D' se ≠ 0 := by
    rw [hζe]
    intro h
    rw [map_eq_zero_iff _ σL.injective, mul_eq_zero] at h
    rcases h with h | h
    · exact hζe0 h
    · apply hnrm0; rw [← hse, h]; rfl
  set μ : T.stageField F T.numBlocks := D' se * (⟨nrm, by
    rcases e with l | j | p
    · simp only [hnrm, Sum.isLeft_inl, if_true]; exact hcm _
    · simp only [hnrm, Sum.isLeft_inr, Bool.false_eq_true, if_false]; exact one_mem _
    · simp only [hnrm, Sum.isLeft_inr, Bool.false_eq_true, if_false]; exact one_mem _⟩ : T.stageField F T.numBlocks)⁻¹
    with hμ
  have hnrmL0 : (⟨nrm, by
    rcases e with l | j | p
    · simp only [hnrm, Sum.isLeft_inl, if_true]; exact hcm _
    · simp only [hnrm, Sum.isLeft_inr, Bool.false_eq_true, if_false]; exact one_mem _
    · simp only [hnrm, Sum.isLeft_inr, Bool.false_eq_true, if_false]; exact one_mem _⟩ : T.stageField F T.numBlocks) ≠ 0 :=
    fun h => hnrm0 (congrArg Subtype.val h)
  have hμ0 : μ ≠ 0 := mul_ne_zero hDse0 (inv_ne_zero hnrmL0)

  have hbas' : c.IsBasisDerivation e (μ⁻¹ • D') := by
    intro e' s hs
    rw [Derivation.smul_apply, smul_eq_mul]
    by_cases hee : e = e'
    · subst hee
      have hss : s = se := Subtype.ext hs
      subst hss
      have hD0 : ((D' se : T.stageField F T.numBlocks) : Ω) ≠ 0 := fun h => hDse0 (Subtype.ext h)
      rw [if_pos rfl, hμ]
      push_cast
      rw [← hnrm]
      field_simp
    · obtain ⟨ζ, -, hζ⟩ := hD'coord e' s hs
      have h0 : c.basisDerivation e s = 0 := Subtype.ext (by rw [hbasis e' s hs, if_neg hee]; rfl)
      rw [hζ, h0, mul_zero, map_zero, mul_zero, if_neg hee]; rfl
  have huniq := ((hL10 T hT c hc).1 e).unique hbas' hbasis
  have hD'eq : D' = μ • c.basisDerivation e := by
    rw [← huniq, smul_smul, mul_inv_cancel₀ hμ0, one_smul]
  refine ⟨μ, hμ0, fun s => ?_⟩
  rw [← hD' s, hD'eq, Derivation.smul_apply, smul_eq_mul]

end Conj3

section Conj4
variable (hF : F.IsMonomialFrame) (hL1 : MonomialExpansionFacts K F) (hB : TowerFieldsBasicFacts K F) {T : BlockTower Ω} (hT : T.IsBlockTower F)
  (hTK : ∀ p, T.elemAt p ∈ K) (c : TowerChart F T) (hc : c.IsTowerChart) (hKh : ∀ p, c.center p ∈ henselizationField K)
  (hL10 : ChartDerivationLatticeBasis K F) {σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K} (hσ : σ ∈ decompositionGroup K)
include hF hL1 hB hT hTK hc hKh hL10 hσ

theorem basisDerivation_conj_at_coord (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) (μ : T.stageField F T.numBlocks)
    (hμ : ∀ s : T.stageField F T.numBlocks, galoisRestrictLJ hF hB hT hTK hσ (c.basisDerivation e s) = μ * c.basisDerivation e (galoisRestrictLJ hF hB hT hTK hσ s)) :
    ∃ ζ : Ω, (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) ∧
      ((σ ⟨c.coord e, LJ_le_Ka hB hT (chart_coord_mem_L c hT hc hB e)⟩ : algClosureInCompletion K) : Ω) = ζ * c.coord e ∧
      ((galoisRestrictLJ hF hB hT hTK hσ (c.basisDerivation e ⟨c.coord e, chart_coord_mem_L c hT hc hB e⟩) : T.stageField F T.numBlocks) : Ω) =
        (μ : Ω) * ζ * ((c.basisDerivation e ⟨c.coord e, chart_coord_mem_L c hT hc hB e⟩ : T.stageField F T.numBlocks) : Ω) := by
  have : CharZero (T.stageField F T.numBlocks) := (algebraMap (T.stageField F T.numBlocks) Ω).charZero
  have hle := LJ_le_Ka hB hT
  have hcm : ∀ e', c.coord e' ∈ T.stageField F T.numBlocks := fun e' => chart_coord_mem_L c hT hc hB e'
  obtain ⟨ζ, hζL, ⟨n, hn, hζn⟩, hζ⟩ := decompositionGroup_coord_eq_rootOfUnity_mul hF hL1 hB hT hTK c hc hKh hσ e (hle (hcm e))
  refine ⟨ζ, ⟨n, hn, hζn⟩, hζ, ?_⟩
  set se : T.stageField F T.numBlocks := ⟨c.coord e, hcm e⟩
  set ζL : T.stageField F T.numBlocks := ⟨ζ, hζL⟩
  have h1 := hμ se
  have hσse : galoisRestrictLJ hF hB hT hTK hσ se = ζL * se := Subtype.ext (by rw [galoisRestrictLJ_apply]; exact hζ)
  have hζθ : c.basisDerivation e ζL = 0 := derivation_eq_zero_of_pow_eq_one (c.basisDerivation e) hn (Subtype.ext (by simp [ζL, hζn]))
  rw [hσse, Derivation.leibniz, hζθ, smul_zero, add_zero, smul_eq_mul] at h1
  have h2 := congrArg Subtype.val h1
  push_cast at h2
  rw [h2]; ring

theorem basisDerivation_commute_of_x_or_t (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) (he : e.isLeft ∨ ∃ j, e = .inr (.inl j)) :
    ∀ s : T.stageField F T.numBlocks, galoisRestrictLJ hF hB hT hTK hσ (c.basisDerivation e s) = c.basisDerivation e (galoisRestrictLJ hF hB hT hTK hσ s) := by
  obtain ⟨μ, hμ0, hμ⟩ := exists_basisDerivation_conj hF hL1 hB hT hTK c hc hKh hL10 hσ e
  obtain ⟨ζ, ⟨n, hn, hζn⟩, hζ, hnrm⟩ := basisDerivation_conj_at_coord hF hL1 hB hT hTK c hc hKh hL10 hσ e μ hμ
  have hζ0 : ζ ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at hζn; exact zero_ne_one hζn
  have hbasis := basisDerivation_isBasisDerivation c hc hL10 hT e
  set se : T.stageField F T.numBlocks := ⟨c.coord e, chart_coord_mem_L c hT hc hB e⟩
  have hμ1 : μ = 1 := by
    rcases he with he | ⟨j, rfl⟩
    · rcases e with l | j | p
      · have hb : c.basisDerivation (.inl l) se = se := Subtype.ext (by rw [hbasis (.inl l) se rfl, if_pos rfl]; rfl)
        rw [hb, galoisRestrictLJ_apply] at hnrm
        have hnrm' : ζ * c.coord (.inl l) = (μ : Ω) * ζ * c.coord (.inl l) := by
          rw [← hζ]; exact hnrm
        have hx0 : c.coord (.inl l) ≠ 0 := hF.valuePow_ne_zero _ (hc.isBaseChart.exponent_mem l)
        apply Subtype.ext
        have : ζ * c.coord (.inl l) * ((μ : Ω) - 1) = 0 := by linear_combination -hnrm'
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h (mul_ne_zero hζ0 hx0)
        · show (μ : Ω) = 1; linear_combination h
      · simp at he
      · simp at he
    · have hb : c.basisDerivation (.inr (.inl j)) se = 1 := Subtype.ext (by rw [hbasis (.inr (.inl j)) se rfl, if_pos rfl]; rfl)
      rw [hb, map_one] at hnrm
      have ht : σ ⟨c.coord (.inr (.inl j)), LJ_le_Ka hB hT (chart_coord_mem_L c hT hc hB _)⟩ =
          ⟨c.coord (.inr (.inl j)), LJ_le_Ka hB hT (chart_coord_mem_L c hT hc hB _)⟩ :=
        (hL1.2.2.2.2.2 σ hσ).2.1 j _ rfl
      rw [ht] at hζ
      have hζ1 : ζ = 1 := by
        have hne : c.coord (.inr (.inl j)) ≠ 0 := Foliation.Curves.Local.ThickTowers.residueCoord_ne_zero hF j
        have h3 : c.coord (.inr (.inl j)) = ζ * c.coord (.inr (.inl j)) := hζ
        have : (ζ - 1) * c.coord (.inr (.inl j)) = 0 := by linear_combination -h3
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne)
      rw [hζ1] at hnrm
      apply Subtype.ext
      show (μ : Ω) = 1
      have := hnrm; push_cast at this; linear_combination -this
  intro s
  rw [hμ s, hμ1, one_mul]

theorem basisDerivation_conj_u (p : T.Index) :
    ∃ μ : T.stageField F T.numBlocks, ∃ ζ : Ω, (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) ∧
      ((σ ⟨c.normalizedCoord p, LJ_le_Ka hB hT (chart_coord_mem_L c hT hc hB (.inr (.inr p)))⟩ : algClosureInCompletion K) : Ω) = ζ * c.normalizedCoord p ∧
      (μ : Ω) * ζ = 1 ∧
      ∀ s : T.stageField F T.numBlocks, galoisRestrictLJ hF hB hT hTK hσ (c.basisDerivation (.inr (.inr p)) s) =
        μ * c.basisDerivation (.inr (.inr p)) (galoisRestrictLJ hF hB hT hTK hσ s) := by
  obtain ⟨μ, hμ0, hμ⟩ := exists_basisDerivation_conj hF hL1 hB hT hTK c hc hKh hL10 hσ (.inr (.inr p))
  obtain ⟨ζ, hζn, hζ, hnrm⟩ := basisDerivation_conj_at_coord hF hL1 hB hT hTK c hc hKh hL10 hσ _ μ hμ
  have hbasis := basisDerivation_isBasisDerivation c hc hL10 hT (.inr (.inr p))
  have hb : c.basisDerivation (.inr (.inr p)) ⟨c.coord (.inr (.inr p)), chart_coord_mem_L c hT hc hB _⟩ = 1 :=
    Subtype.ext (by rw [hbasis (.inr (.inr p)) _ rfl, if_pos rfl]; rfl)
  rw [hb, map_one] at hnrm
  refine ⟨μ, ζ, hζn, hζ, ?_, hμ⟩
  have := hnrm; push_cast at this; linear_combination -this

end Conj4

section Final
variable (hF : F.IsMonomialFrame) (hL1 : MonomialExpansionFacts K F) (hL2 : HenselisationFixedFieldAveraging K) (hB : TowerFieldsBasicFacts K F) (hL10 : ChartDerivationLatticeBasis K F)
  (hL15 : MaxThickTowerDerivationStructure K F)

include hL15 in
theorem exists_norm_bound_of_mem_boundedDerivations (θ : Derivation k Ω Ω) (hθ : θ ∈ Derivations.boundedDerivations k Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, ‖θ z‖ ≤ C * ‖z‖ := by
  have hb : ⊥ < derivationOrder θ := (hL15.2.2.2.2.2.1 θ).mp hθ
  obtain ⟨c0, -, hc⟩ := EReal.lt_iff_exists_real_btwn.mp hb
  exact ⟨Real.exp (-c0), Real.exp_pos _, fun z => coe_le_phi_iff_derivationOrderGeOn.mp hc.le z trivial⟩

include hL2 in
theorem mem_completionIn_of_gmaps {z : Ω} (H : ∀ σ ∈ decompositionGroup K, ContinuousExtensionMapsTo K σ z z) : z ∈ completionIn K := by
  rw [← hL2.2.1]; exact H

include hF hB hL15 in

theorem gmaps_basisDerivationExtension {T : BlockTower Ω} (hT : T.IsMaximalThick F) (hTK : ∀ p, T.elemAt p ∈ K) (c : TowerChart F T)
    (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) {σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K} (hσ : σ ∈ decompositionGroup K) (μ : T.stageField F T.numBlocks)
    (hconj : ∀ s : T.stageField F T.numBlocks, galoisRestrictLJ hF hB hT.1 hTK hσ (c.basisDerivation e s) =
      μ * c.basisDerivation e (galoisRestrictLJ hF hB hT.1 hTK hσ s)) :
    ∀ h h' : Ω, ContinuousExtensionMapsTo K σ h h' → ContinuousExtensionMapsTo K σ (basisDerivationExtension c e h) ((μ : Ω) * basisDerivationExtension c e h') := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_bound_of_mem_boundedDerivations hL15 _ (basisDerivationExtension_mem_boundedDerivations_and_extends hL15 hT c e).1
  have hspec := (basisDerivationExtension_mem_boundedDerivations_and_extends hL15 hT c e).2
  have hle := LJ_le_Ka hB hT.1
  have hdense := hL15.2.1 T hT
  intro h h' H ε hε
  have hM : 0 < C * (‖(μ : Ω)‖ + 1) := by positivity
  set δ := ε / (C * (‖(μ : Ω)‖ + 1)) with hδdef
  have hδ : 0 < δ := div_pos hε hM
  obtain ⟨a, ha1, ha2⟩ := H δ hδ
  obtain ⟨b, hbball, hbL⟩ := Metric.dense_iff.mp hdense (a : Ω) δ hδ
  have hab : ‖(a : Ω) - b‖ < δ := by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hbball; exact hbball
  set sL : T.stageField F T.numBlocks := ⟨b, hbL⟩
  set z : T.stageField F T.numBlocks := c.basisDerivation e sL
  have hCδ : C * δ ≤ ε := by
    rw [hδdef, show C * (ε / (C * (‖(μ : Ω)‖ + 1))) = ε / (‖(μ : Ω)‖ + 1) by field_simp]
    exact div_le_self hε.le (by linarith [norm_nonneg (μ : Ω)])
  have hCδ' : ∀ x : Ω, ‖x‖ < δ → ‖(μ : Ω)‖ * (C * ‖x‖) < ε := by
    intro x hx
    calc ‖(μ : Ω)‖ * (C * ‖x‖) ≤ (‖(μ : Ω)‖ + 1) * (C * ‖x‖) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < (‖(μ : Ω)‖ + 1) * (C * δ) := by
          apply mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hx hC0); positivity
      _ = ε := by rw [hδdef]; field_simp
  refine ⟨⟨z, hle z.2⟩, ?_, ?_⟩
  · show ‖basisDerivationExtension c e h - (z : Ω)‖ < ε
    rw [show (z : Ω) = basisDerivationExtension c e b from (hspec sL).symm, ← map_sub]
    have hhb : ‖h - b‖ < δ := by
      have : h - b = (h - a) + ((a : Ω) - b) := by ring
      rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha1 hab)
    exact (hC _).trans_lt (lt_of_lt_of_le (mul_lt_mul_of_pos_left hhb hC0) hCδ)
  · have hσz : ((σ ⟨z, hle z.2⟩ : algClosureInCompletion K) : Ω) = (μ : Ω) * basisDerivationExtension c e ((σ ⟨b, hle hbL⟩ : algClosureInCompletion K) : Ω) := by
      have := congrArg Subtype.val (hconj sL)
      rw [galoisRestrictLJ_apply] at this
      rw [this]
      push_cast
      rw [show ((σ ⟨b, hle hbL⟩ : algClosureInCompletion K) : Ω) = ((galoisRestrictLJ hF hB hT.1 hTK hσ sL : T.stageField F T.numBlocks) : Ω) from rfl,
        hspec]
    rw [hσz, ← mul_sub, ← map_sub, norm_mul]
    have hσab : ‖((σ a : algClosureInCompletion K) : Ω) - ((σ ⟨b, hle hbL⟩ : algClosureInCompletion K) : Ω)‖ < δ := by
      have := hσ.2 (a - ⟨b, hle hbL⟩)
      rw [map_sub] at this
      push_cast at this
      rw [this]; exact hab
    have hh'b : ‖h' - ((σ ⟨b, hle hbL⟩ : algClosureInCompletion K) : Ω)‖ < δ := by
      have : h' - ((σ ⟨b, hle hbL⟩ : algClosureInCompletion K) : Ω) =
          (h' - σ a) + (((σ a : algClosureInCompletion K) : Ω) - ((σ ⟨b, hle hbL⟩ : algClosureInCompletion K) : Ω)) := by ring
      rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha2 hσab)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)) (hCδ' _ hh'b)

end Final

section L8
variable (hF : F.IsMonomialFrame) (hL1 : MonomialExpansionFacts K F) (hL2 : HenselisationFixedFieldAveraging K) (hB : TowerFieldsBasicFacts K F) (hL10 : ChartDerivationLatticeBasis K F)
  (hL15 : MaxThickTowerDerivationStructure K F)

theorem add_mem_khat {a b : Ω} (ha : a ∈ completionIn K) (hb : b ∈ completionIn K) : a + b ∈ completionIn K :=
  (K.toSubfield.topologicalClosure).add_mem ha hb
theorem sub_mem_khat {a b : Ω} (ha : a ∈ completionIn K) (hb : b ∈ completionIn K) : a - b ∈ completionIn K :=
  (K.toSubfield.topologicalClosure).sub_mem ha hb
theorem mul_mem_khat {a b : Ω} (ha : a ∈ completionIn K) (hb : b ∈ completionIn K) : a * b ∈ completionIn K :=
  (K.toSubfield.topologicalClosure).mul_mem ha hb
theorem inv_mem_khat {a : Ω} (ha : a ∈ completionIn K) : a⁻¹ ∈ completionIn K :=
  (K.toSubfield.topologicalClosure).inv_mem ha
theorem sum_mem_khat {ι : Type*} (s : Finset ι) {f : ι → Ω} (h : ∀ i ∈ s, f i ∈ completionIn K) :
    ∑ i ∈ s, f i ∈ completionIn K :=
  (K.toSubfield.topologicalClosure).sum_mem h
theorem ratCast_mem_khat (q : ℚ) : (q : Ω) ∈ completionIn K := by
  apply subset_closure
  rw [← map_ratCast (algebraMap k Ω) q]
  exact K.algebraMap_mem _

include hF hL1 hL2 hB hL10 hL15 in

theorem basisDerivationExtension_mem_khat_of_x_or_t {T : BlockTower Ω} (hT : T.IsMaximalThick F) (hTK : ∀ p, T.elemAt p ∈ K) (c : TowerChart F T)
    (hc : c.IsTowerChart) (hKh : ∀ p, c.center p ∈ henselizationField K) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index)
    (he : e.isLeft ∨ ∃ j, e = .inr (.inl j)) (σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K) (hσ : σ ∈ decompositionGroup K) :
    ∀ h h' : Ω, ContinuousExtensionMapsTo K σ h h' → ContinuousExtensionMapsTo K σ (basisDerivationExtension c e h) (basisDerivationExtension c e h') := by
  have hconj : ∀ s, galoisRestrictLJ hF hB hT.1 hTK hσ (c.basisDerivation e s) = 1 * c.basisDerivation e (galoisRestrictLJ hF hB hT.1 hTK hσ s) :=
    fun s => by rw [one_mul]; exact basisDerivation_commute_of_x_or_t hF hL1 hB hT.1 hTK c hc hKh hL10 hσ e he s
  intro h h' H
  have := gmaps_basisDerivationExtension hF hB hL15 hT hTK c e hσ 1 hconj h h' H
  simpa using this

include hF hL1 hL2 hB hL10 hL15 in

theorem residueSplittingMapsIntoKhat : ResidueSplittingMapsIntoKhat K F := by
  intro D hD hDK Tn hTn hTnK cn hcn hKh abar bbar habar hbbar z hz
  have hxK : ∀ l, F.valueCoord l ∈ completionIn K := fun l => subset_closure (hF.valueCoord_mem l)
  have hinv : ∀ e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ Tn.Index, (e.isLeft ∨ ∃ j, e = .inr (.inl j)) →
      basisDerivationExtension cn e z ∈ completionIn K := by
    intro e he
    apply mem_completionIn_of_gmaps hL2
    intro σ hσ
    exact basisDerivationExtension_mem_khat_of_x_or_t hF hL1 hL2 hB hL10 hL15 hTn hTnK cn hcn hKh e he σ hσ z z
      (gmaps_const hL2 hσ (subset_closure hz))
  unfold splitDerivationNoTie lowPartNoTie
  rw [Derivation.coe_sub, Pi.sub_apply, Derivation.coe_add, Pi.add_apply, derivation_sum_smul_apply,
    derivation_sum_smul_apply]
  refine sub_mem_khat (hDK z (subset_closure hz))
    (add_mem_khat (sum_mem_khat _ fun l _ => mul_mem_khat ?_ ?_) (sum_mem_khat _ fun j _ => mul_mem_khat ?_ ?_))
  · exact sub_mem_khat (Foliation.Curves.Local.ThickTowers.div_mem_completionIn (hDK _ (hxK l)) (hxK l)) (hL2.1 (habar l).2)
  · rw [natLogDerivX_eq_natLogDerivXComb hF hL10 hL15 hB hTn cn hcn l]
    unfold natLogDerivXComb
    rw [derivation_sum_smul_apply]
    exact sum_mem_khat _ fun m _ => mul_mem_khat (ratCast_mem_khat _) (hinv (.inl m) (Or.inl rfl))
  · exact sub_mem_khat (hDK _ (subset_closure (hF.residueCoord_mem j))) (hL2.1 (hbbar j).2)
  · exact hinv (.inr (.inl j)) (Or.inr ⟨j, rfl⟩)

include hF hL1 hL2 hB hL10 hL15 in

theorem tieElementSplittingMapsIntoKhat : TieElementSplittingMapsIntoKhat K F := by
  intro D hD hDK Tn hTn hTnK cn hcn hKh i w hwK z hz
  have hDK' : ∀ c ∈ K, D c ∈ completionIn K := fun c hc => hDK c (subset_closure hc)
  have hle := LJ_le_Ka hB hTn.1
  have hcm : ∀ e, cn.coord e ∈ algClosureInCompletion K := fun e => hle (chart_coord_mem_L cn hTn.1 hcn hB e)
  have hinv : ∀ e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ Tn.Index, (e.isLeft ∨ ∃ j, e = .inr (.inl j)) →
      ∀ z ∈ K, ∀ σ ∈ decompositionGroup K, ContinuousExtensionMapsTo K σ (basisDerivationExtension cn e z) (basisDerivationExtension cn e z) := by
    intro e he z hz σ hσ
    exact basisDerivationExtension_mem_khat_of_x_or_t hF hL1 hL2 hB hL10 hL15 hTn hTnK cn hcn hKh e he σ hσ z z
      (gmaps_const hL2 hσ (subset_closure hz))
  have hE : ∀ z ∈ K, (D - lowPartTie cn i D) z ∈ completionIn K := by
    intro z hz
    unfold lowPartTie
    rw [Derivation.coe_sub, Pi.sub_apply, Derivation.coe_add, Pi.add_apply, Derivation.coe_add,
      Pi.add_apply, derivation_sum_smul_apply, derivation_sum_smul_apply, derivation_sum_smul_apply]
    refine sub_mem_khat (hDK' z hz) (add_mem_khat (add_mem_khat (sum_mem_khat _ fun m _ => ?_)
      (sum_mem_khat _ fun j _ => mul_mem_khat (hDK' _ (hF.residueCoord_mem j))
        (mem_completionIn_of_gmaps hL2 (hinv (.inr (.inl j)) (Or.inr ⟨j, rfl⟩) z hz))))
      (sum_mem_khat _ fun p _ => ?_))
    · apply mem_completionIn_of_gmaps hL2
      intro σ hσ
      obtain ⟨ζ, -, ⟨n, hn, hζn⟩, hζ⟩ :=
        decompositionGroup_coord_eq_rootOfUnity_mul hF hL1 hB hTn.1 hTnK cn hcn hKh hσ (.inl m) (hcm (.inl m))
      have hx0 : cn.monomial m ≠ 0 := hF.valuePow_ne_zero _ (hcn.isBaseChart.exponent_mem m)
      have hζ0 : ζ ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at hζn; exact zero_ne_one hζn
      have hG1 : ContinuousExtensionMapsTo K σ (cn.monomial m) (ζ * cn.monomial m) := by
        have := gmaps_ka (σ := σ) (⟨cn.coord (.inl m), hcm (.inl m)⟩ : algClosureInCompletion K)
        rw [hζ] at this; exact this
      have hG2 := gmaps_derivation hL2 hL15 D hD hDK' hσ _ _ hG1
      rw [D.leibniz, derivation_eq_zero_of_pow_eq_one D hn hζn, smul_zero, add_zero, smul_eq_mul] at hG2
      have hG3 := gmaps_inv hσ hG1 hx0
      have hG := gmaps_mul (gmaps_mul hG2 hG3) (hinv (.inl m) (Or.inl rfl) z hz σ hσ)
      have e1 : ζ * D (cn.monomial m) * (ζ * cn.monomial m)⁻¹ * basisDerivationExtension cn (.inl m) z =
          D (cn.monomial m) / cn.monomial m * basisDerivationExtension cn (.inl m) z := by field_simp
      rw [e1, ← div_eq_mul_inv] at hG
      exact hG
    · apply mem_completionIn_of_gmaps hL2
      intro σ hσ
      obtain ⟨μ, ζ, ⟨n, hn, hζn⟩, hζ, hμζ, hconj⟩ :=
        basisDerivation_conj_u hF hL1 hB hTn.1 hTnK cn hcn hKh hL10 hσ p
      have hG1 : ContinuousExtensionMapsTo K σ (cn.normalizedCoord p) (ζ * cn.normalizedCoord p) := by
        have := gmaps_ka (σ := σ) (⟨cn.normalizedCoord p, hcm (.inr (.inr p))⟩ : algClosureInCompletion K)
        rw [hζ] at this; exact this
      have hG2 := gmaps_derivation hL2 hL15 D hD hDK' hσ _ _ hG1
      rw [D.leibniz, derivation_eq_zero_of_pow_eq_one D hn hζn, smul_zero, add_zero, smul_eq_mul] at hG2
      have hG4 := gmaps_basisDerivationExtension hF hB hL15 hTn hTnK cn (.inr (.inr p)) hσ μ hconj z z
        (gmaps_const hL2 hσ (subset_closure hz))
      have hG := gmaps_mul hG2 hG4
      have e1 : ζ * D (cn.normalizedCoord p) * ((μ : Ω) * basisDerivationExtension cn (.inr (.inr p)) z) =
          D (cn.normalizedCoord p) * basisDerivationExtension cn (.inr (.inr p)) z := by
        linear_combination (D (cn.normalizedCoord p) * basisDerivationExtension cn (.inr (.inr p)) z) * hμζ
      rw [e1] at hG
      exact hG
  unfold splitDerivationTie splitFactorTie
  rw [Derivation.smul_apply, smul_eq_mul]
  exact mul_mem_khat (inv_mem_khat (hE w hwK)) (hE z hz)

end L8

end Foliation.Curves.Local.ThickTowers
