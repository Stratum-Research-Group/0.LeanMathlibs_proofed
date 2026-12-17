import Desingularization.SemistableReduction.StableCharts.ProductChartAtlas
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart
open Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap Desingularization.SemistableReduction.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → IsometricFamily K a}
  {nA : ℕ} {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

open Classical in
structure ChartTowerData (S : ProductChartAtlas K a) (TH : ThetaPushAxioms k Ω p K a FF Θ Θi) (Lt : ExtendedLetters K a FF ℓA Θ Θi) where
  hB : LargeField k Ω
  hK : Algebra.EssFiniteType k K
  hG : IsGaussTuple (normValuation Ω) K.val a 1
  hL : HasGaussPointsOverValuation k (adjoinValuation K a) Ω
  j : ℕ → S.𝒜.ι
  ρ : ℝ≥0
  ρ_gt : 1 < ρ
  m : Fin (numLetters n nA) → (Fin e → Ω) → (S.𝒜.R (j 0) →+* Ω) → (S.𝒜.R (j 0) →+* Ω)
  hj : ∀ l, S.𝒜.le (j l) (j (l+1))
  ind : ∀ c, IsInducedPointMap S.𝒜 (letters Lt c) 31 j ρ (m c)
  ex : ∀ r, ∀ Q ∈ S.𝒜.extendablePoints Ω (j 0) (j 4), ∀ z : Fin (e + e) → Ω, (∀ c, ‖z c‖₊ ≤ ρ) →
    evalWord m (exactWordsLeft n nA e r) z Q = evalWord m (exactWordsRight n nA e r) z Q
  θ : ℝ≥0
  tt : Finset (adjoinTuple K a)
  tt_mem : ∀ i (f : adjoinTuple K a), (f : Ω) = Sum.elim (S.eA (j 0)).y (S.eA (j 0)).W i → f ∈ tt
  Lo' : Fin (1 + n + n + nA) → Fin e → MvPolynomial (Fin e) (MvPolynomial (Fin (e + e)) (S.𝒜.R (j 5)))
  hLo : ∀ r l, MvPolynomial.map (MvPolynomial.map (Subring.inclusion (S.𝒜.R_le (j 5)))) (Lo' r l) = nearLowerTerms TH r l
  near : ∀ (h : S.𝒜.R (j 0) ≤ S.𝒜.R (j 5)), ∀ π ∈ S.𝒜.centredPoints Ω (j 5), ∀ r (z : Fin (e + e) → Ω) (z' : Fin e → Ω),
    (∀ c, ‖z c‖₊ ≤ ρ) → (∀ c, ‖z' c‖₊ ≤ ρ) → (∀ l, z' l ^ (p ^ TH.D) + eval₂ (Desingularization.HenselianFunctions.evalPoint π z) z' (Lo' r l) = 0) →
    IsCloseOnChart S.𝒜 (j 0) (tt.subtype _) θ (evalWord m (nearWordsLeft n nA e r) (Fin.append z z') (π.comp (Subring.inclusion h)))
      (evalWord m (nearWordsRight n nA e r) (Fin.append z z') (π.comp (Subring.inclusion h)))
  ψR : ∀ t l jj i, ∃ f : S.𝒜.R (j 5), ((f : adjoinTuple K a) : Ω) = (TH.ψ t l jj).coeff i
  Ctop : MonomialChart (normValuation Ω) K
  top : (S.eA (j 31)).IsDominatedBy Ctop
  g_mem : ∀ t, ∀ f ∈ (S.eA (j 0)).R, (FF t).g f ∈ localHenselization (normValuation Ω) (productChartRing Ctop a) ∧
    (FF t).g.symm f ∈ localHenselization (normValuation Ω) (productChartRing Ctop a)
  ψ_mem : ∀ t l jj i, (TH.ψ t l jj).coeff i ∈ productChartRing Ctop a ∧
    (FF t).g.symm ((TH.ψ t l jj).coeff i) ∈ localHenselization (normValuation Ω) (productChartRing Ctop a)

namespace ChartTowerData
variable {S : ProductChartAtlas K a} {TH : ThetaPushAxioms k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTowerData S TH Lt)

abbrev baseChart : MonomialChart (normValuation Ω) K := S.eA (D.j 0)

abbrev baseIdentification : SameElements (S.𝒜.R (D.j 0)) (productChartRing D.baseChart a) := S.same (D.j 0)

def extendablePoints (l : ℕ) : Set (productChartRing D.baseChart a →ₐ[k] Ω) := {Q | pointRingHom D.baseIdentification Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (5 * l))}

noncomputable def thetaAction (b : Bool) (s : Fin e → Ω) (Q : productChartRing D.baseChart a →ₐ[k] Ω) : productChartRing D.baseChart a →ₐ[k] Ω :=
  toAlgHomOrDefault D.baseIdentification (D.m (thetaLetterIndex n nA b) s (pointRingHom D.baseIdentification Q)) Q
noncomputable def familyAction (b : Bool) (t : Fin n) (Q : productChartRing D.baseChart a →ₐ[k] Ω) : productChartRing D.baseChart a →ₐ[k] Ω :=
  toAlgHomOrDefault D.baseIdentification (D.m (familyLetterIndex n nA b t) (fun _ => 0) (pointRingHom D.baseIdentification Q)) Q
noncomputable def extraLetterAction (l : Fin nA) (c : Ω) (Q : productChartRing D.baseChart a →ₐ[k] Ω) : productChartRing D.baseChart a →ₐ[k] Ω :=
  toAlgHomOrDefault D.baseIdentification (D.m (extraLetterIndex n nA l) (fun _ => c) (pointRingHom D.baseIdentification Q)) Q

theorem isDominatedBy_chartIndex_of_le {l l' : ℕ} (h : l ≤ l') : S.𝒜.le (D.j l) (D.j l') := by
  induction l', h using Nat.le_induction with
  | base => exact S.𝒜.le_refl _
  | succ l' _ ih => exact S.𝒜.le_trans _ _ _ ih (D.hj l')

theorem atlasLevel_subset_of_le {l l' : ℕ} (h : l ≤ l') : S.𝒜.extendablePoints Ω (D.j 0) (D.j l') ⊆ S.𝒜.extendablePoints Ω (D.j 0) (D.j l) := by
  rintro Q ⟨h1, π, hπ, rfl⟩
  refine ⟨S.𝒜.le_R _ _ (D.isDominatedBy_chartIndex_of_le (Nat.zero_le l)), _, comp_inclusion_mem_centredPoints S.𝒜 (D.isDominatedBy_chartIndex_of_le h) hπ, ?_⟩
  ext f; rfl

theorem isScalarCompatible_of_mem_level {l : ℕ} {Q : S.𝒜.R (D.j 0) →+* Ω} (hQ : Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j l)) : IsScalarCompatible Q := by
  obtain ⟨h1, π, hπ, rfl⟩ := hQ
  intro c f hf
  have e : (Subring.inclusion h1 f) = ⟨_, S.𝒜.k_mem (D.j l) c⟩ := Subtype.ext (Subtype.ext (by simpa using hf))
  rw [RingHom.comp_apply, e]; exact hπ.1 c

theorem norm_mul_le_one {ν : Ω} {r : ℝ≥0} {s : Ω} (hν : ‖ν‖₊ = r) (hρ : D.ρ * r ≤ 1) (hs : ‖s‖₊ ≤ D.ρ) : ‖ν * s‖ ≤ 1 := by
  have : ‖ν * s‖₊ ≤ 1 := by
    rw [nnnorm_mul, hν]
    calc r * ‖s‖₊ ≤ r * D.ρ := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = D.ρ * r := mul_comm _ _
      _ ≤ 1 := hρ
  exact_mod_cast this

theorem letterMap_mem_level_of_mem_centredPoints (c : Fin (numLetters n nA)) {L : ℕ} (hL : L < 31) (h : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j (L+1)))
    {π : S.𝒜.R (D.j (L+1)) →+* Ω} (hπ : π ∈ S.𝒜.centredPoints Ω (D.j (L+1))) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖₊ ≤ D.ρ) :
    D.m c s (π.comp (Subring.inclusion h)) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j L) := by
  obtain ⟨ν, T, hT, hρν, hπν, hm⟩ := D.ind c L hL
  have h' : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j L) := S.𝒜.le_R _ _ (D.isDominatedBy_chartIndex_of_le (Nat.zero_le L))
  rw [hm h h' π hπ s hs]
  exact ⟨h', _, hT.2.1 π hπ _ fun i => D.norm_mul_le_one (hπν π hπ) hρν (hs i), rfl⟩

theorem letterMap_mem_level_of_mem_level_succ (c : Fin (numLetters n nA)) {L : ℕ} (hL : L < 31) {Q : S.𝒜.R (D.j 0) →+* Ω}
    (hQ : Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (L+1))) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖₊ ≤ D.ρ) :
    D.m c s Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j L) := by
  obtain ⟨h, π, hπ, rfl⟩ := hQ
  exact D.letterMap_mem_level_of_mem_centredPoints c hL h hπ hs

theorem pointRingHom_thetaLetterMap_eq_and_mem_level {b : Bool} {s : Fin e → Ω} {Q : productChartRing D.baseChart a →ₐ[k] Ω} {L : ℕ} (hL : L < 31)
    (hQ : pointRingHom D.baseIdentification Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (L+1))) (hs : ∀ i, ‖s i‖₊ ≤ D.ρ) :
    pointRingHom D.baseIdentification (D.thetaAction b s Q) = D.m (thetaLetterIndex n nA b) s (pointRingHom D.baseIdentification Q) ∧
      pointRingHom D.baseIdentification (D.thetaAction b s Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j L) := by
  have h1 := D.letterMap_mem_level_of_mem_level_succ (thetaLetterIndex n nA b) hL hQ hs
  have h2 := pointRingHom_toAlgHomOrDefault D.baseIdentification (D.isScalarCompatible_of_mem_level h1) Q
  exact ⟨h2, h2 ▸ h1⟩

theorem pointRingHom_phiLetterMap_eq_and_mem_level {b : Bool} {t : Fin n} {Q : productChartRing D.baseChart a →ₐ[k] Ω} {L : ℕ} (hL : L < 31)
    (hQ : pointRingHom D.baseIdentification Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (L+1))) :
    pointRingHom D.baseIdentification (D.familyAction b t Q) = D.m (familyLetterIndex n nA b t) (fun _ => 0) (pointRingHom D.baseIdentification Q) ∧
      pointRingHom D.baseIdentification (D.familyAction b t Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j L) := by
  have h1 := D.letterMap_mem_level_of_mem_level_succ (familyLetterIndex n nA b t) hL hQ (s := fun _ => 0) (fun i => by simp)
  have h2 := pointRingHom_toAlgHomOrDefault D.baseIdentification (D.isScalarCompatible_of_mem_level h1) Q
  exact ⟨h2, h2 ▸ h1⟩

theorem pointRingHom_axisLetterMap_eq_and_mem_level {l : Fin nA} {c : Ω} {Q : productChartRing D.baseChart a →ₐ[k] Ω} {L : ℕ} (hL : L < 31)
    (hQ : pointRingHom D.baseIdentification Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (L+1))) (hc : ‖c‖₊ ≤ D.ρ) :
    pointRingHom D.baseIdentification (D.extraLetterAction l c Q) = D.m (extraLetterIndex n nA l) (fun _ => c) (pointRingHom D.baseIdentification Q) ∧
      pointRingHom D.baseIdentification (D.extraLetterAction l c Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j L) := by
  have h1 := D.letterMap_mem_level_of_mem_level_succ (extraLetterIndex n nA l) hL hQ (s := fun _ => c) (fun i => hc)
  have h2 := pointRingHom_toAlgHomOrDefault D.baseIdentification (D.isScalarCompatible_of_mem_level h1) Q
  exact ⟨h2, h2 ▸ h1⟩

theorem level_succ_subset (l : ℕ) : D.extendablePoints (l+1) ⊆ D.extendablePoints l := fun Q hQ =>
  D.atlasLevel_subset_of_le (by omega) hQ

theorem letterMaps_mem_level_of_mem_level_succ : ∀ l < 6, ∀ Q ∈ D.extendablePoints (l+1), (∀ b s, (∀ i, ‖s i‖₊ ≤ D.ρ) → D.thetaAction b s Q ∈ D.extendablePoints l) ∧
    (∀ b t, D.familyAction b t Q ∈ D.extendablePoints l) ∧ ∀ l' c, ‖c‖₊ ≤ D.ρ → D.extraLetterAction l' c Q ∈ D.extendablePoints l := by
  intro l hl Q hQ
  have hQ' : pointRingHom D.baseIdentification Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j ((5 * l + 4) + 1)) := by
    have e : 5 * (l + 1) = (5 * l + 4) + 1 := by ring
    have := hQ; simp only [extendablePoints, Set.mem_ofPred_eq, e] at this; exact this
  have hL : 5 * l + 4 < 31 := by omega
  have hm : 5 * l ≤ 5 * l + 4 := by omega
  refine ⟨fun b s hs => ?_, fun b t => ?_, fun l' c hc => ?_⟩
  · exact D.atlasLevel_subset_of_le hm (D.pointRingHom_thetaLetterMap_eq_and_mem_level hL hQ' hs).2
  · exact D.atlasLevel_subset_of_le hm (D.pointRingHom_phiLetterMap_eq_and_mem_level hL hQ').2
  · exact D.atlasLevel_subset_of_le hm (D.pointRingHom_axisLetterMap_eq_and_mem_level hL hQ' hc).2

end ChartTowerData
end Desingularization.SemistableReduction.FormalFlows.TowerOverChart
