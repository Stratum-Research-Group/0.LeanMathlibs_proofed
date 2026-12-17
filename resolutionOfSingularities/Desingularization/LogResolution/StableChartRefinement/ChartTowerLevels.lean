import Desingularization.LogResolution.StableChartRefinement.ProductChartAtlas
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

open Classical in
structure ChartTower (S : ProductChartAtlas κg K a) (TH : ShiftLetterData k Ω p K a FF Θ Θi) (Lt : ExtendedLetters K a FF ℓA Θ Θi) where
  hB : IsLargeHahnField k Ω
  hK : IsSmallFiniteTypeOverGround κg K
  hG : IsGaussTuple (normValuation Ω) K.val a 1
  hL : HasIsometricGaussPoints k (adjoinValuation K a) Ω
  grA : ∀ l, (ℓA l).gr = groundComapSubfield κg K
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
  tt_mem : ∀ i (f : adjoinTuple K a), (f : Ω) = Sum.elim (S.chart (j 0)).y (S.chart (j 0)).W i → f ∈ tt
  Lo' : Fin (1 + n + n + nA) → Fin e → MvPolynomial (Fin e) (MvPolynomial (Fin (e + e)) (S.𝒜.R (j 5)))
  hLo : ∀ r l, MvPolynomial.map (MvPolynomial.map (Subring.inclusion (S.𝒜.R_le (j 5)))) (Lo' r l) = nearLowerTerms TH r l
  near : ∀ (h : S.𝒜.R (j 0) ≤ S.𝒜.R (j 5)), ∀ π ∈ S.𝒜.centredPoints Ω (j 5), ∀ r (z : Fin (e + e) → Ω) (z' : Fin e → Ω),
    (∀ c, ‖z c‖₊ ≤ ρ) → (∀ c, ‖z' c‖₊ ≤ ρ) → (∀ l, z' l ^ (p ^ TH.D) + eval₂ (Desingularization.HenselianFunctions.evalPoint π z) z' (Lo' r l) = 0) →
    IsCloseOnChart S.𝒜 (j 0) (tt.subtype _) θ (evalWord m (nearWordsLeft n nA e r) (Fin.append z z') (π.comp (Subring.inclusion h)))
      (evalWord m (nearWordsRight n nA e r) (Fin.append z z') (π.comp (Subring.inclusion h)))
  ψR : ∀ t l jj i, ∃ f : S.𝒜.R (j 5), ((f : adjoinTuple K a) : Ω) = (TH.ψ t l jj).coeff i
  Ctop : ValuationChart (normValuation Ω) K
  top : (S.chart (j 31)).IsDominatedBy Ctop
  g_mem : ∀ t, ∀ f ∈ (S.chart (j 0)).R, (FF t).g f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin Ctop a) ∧
    (FF t).g.symm f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin Ctop a)
  ψ_mem : ∀ t l jj i, (TH.ψ t l jj).coeff i ∈ centerSubalgebraSupAdjoin Ctop a ∧
    (FF t).g.symm ((TH.ψ t l jj).coeff i) ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin Ctop a)

namespace ChartTower
variable {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTower S TH Lt)

abbrev baseChart : ValuationChart (normValuation Ω) K := S.chart (D.j 0)

abbrev hasSameElements_base : HasSameElements (S.𝒜.R (D.j 0)) (centerSubalgebraSupAdjoin D.baseChart a) := S.chartRing_eq_centerSubalgebraAdjoin (D.j 0)

def level (l : ℕ) : Set (centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω) := {Q | ringHomOfAlgHom D.hasSameElements_base Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (5 * l))}

noncomputable def thetaAction (b : Bool) (s : Fin e → Ω) (Q : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω) : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω :=
  algHomOfRingHomOrDefault D.hasSameElements_base (D.m (thetaLetterIndex n nA b) s (ringHomOfAlgHom D.hasSameElements_base Q)) Q
noncomputable def familyAction (b : Bool) (t : Fin n) (Q : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω) : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω :=
  algHomOfRingHomOrDefault D.hasSameElements_base (D.m (phiLetterIndex n nA b t) (fun _ => 0) (ringHomOfAlgHom D.hasSameElements_base Q)) Q
noncomputable def extraLetterAction (l : Fin nA) (c : Ω) (Q : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω) : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω :=
  algHomOfRingHomOrDefault D.hasSameElements_base (D.m (letterIndex n nA l) (fun _ => c) (ringHomOfAlgHom D.hasSameElements_base Q)) Q

theorem isCenterOfFiniteType_dominantChart : D.Ctop.IsCenterOfFiniteType κg := S.gLE _ _ (S.isCenterOfFiniteType_chart _) D.top
theorem isCenterOfFiniteType_of_isDominatedBy {C : ValuationChart (normValuation Ω) K} (hC : D.Ctop.IsDominatedBy C) : C.IsCenterOfFiniteType κg := S.gLE _ _ D.isCenterOfFiniteType_dominantChart hC

theorem le_index_of_le {l l' : ℕ} (h : l ≤ l') : S.𝒜.le (D.j l) (D.j l') := by
  induction l', h using Nat.le_induction with
  | base => exact S.𝒜.le_refl _
  | succ l' _ ih => exact S.𝒜.le_trans _ _ _ ih (D.hj l')

theorem atlasLevel_subset_of_le {l l' : ℕ} (h : l ≤ l') : S.𝒜.extendablePoints Ω (D.j 0) (D.j l') ⊆ S.𝒜.extendablePoints Ω (D.j 0) (D.j l) := by
  rintro Q ⟨h1, π, hπ, rfl⟩
  refine ⟨S.𝒜.le_R _ _ (D.le_index_of_le (Nat.zero_le l)), _, comp_inclusion_mem_centredPoints S.𝒜 (D.le_index_of_le h) hπ, ?_⟩
  ext f; rfl

theorem compatible_of_mem_level {l : ℕ} {Q : S.𝒜.R (D.j 0) →+* Ω} (hQ : Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j l)) : RespectsScalars Q := by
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

theorem letterMap_comp_inclusion_mem_atlasLevel (c : Fin (numLetters n nA)) {L : ℕ} (hL : L < 31) (h : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j (L+1)))
    {π : S.𝒜.R (D.j (L+1)) →+* Ω} (hπ : π ∈ S.𝒜.centredPoints Ω (D.j (L+1))) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖₊ ≤ D.ρ) :
    D.m c s (π.comp (Subring.inclusion h)) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j L) := by
  obtain ⟨ν, T, hT, hρν, hπν, hm⟩ := D.ind c L hL
  have h' : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j L) := S.𝒜.le_R _ _ (D.le_index_of_le (Nat.zero_le L))
  rw [hm h h' π hπ s hs]
  exact ⟨h', _, hT.2.1 π hπ _ fun i => D.norm_mul_le_one (hπν π hπ) hρν (hs i), rfl⟩

theorem letterMap_mem_atlasLevel_of_mem_succ (c : Fin (numLetters n nA)) {L : ℕ} (hL : L < 31) {Q : S.𝒜.R (D.j 0) →+* Ω}
    (hQ : Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (L+1))) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖₊ ≤ D.ρ) :
    D.m c s Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j L) := by
  obtain ⟨h, π, hπ, rfl⟩ := hQ
  exact D.letterMap_comp_inclusion_mem_atlasLevel c hL h hπ hs

theorem ringHomOfAlgHom_shiftMap {b : Bool} {s : Fin e → Ω} {Q : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω} {L : ℕ} (hL : L < 31)
    (hQ : ringHomOfAlgHom D.hasSameElements_base Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (L+1))) (hs : ∀ i, ‖s i‖₊ ≤ D.ρ) :
    ringHomOfAlgHom D.hasSameElements_base (D.thetaAction b s Q) = D.m (thetaLetterIndex n nA b) s (ringHomOfAlgHom D.hasSameElements_base Q) ∧
      ringHomOfAlgHom D.hasSameElements_base (D.thetaAction b s Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j L) := by
  have h1 := D.letterMap_mem_atlasLevel_of_mem_succ (thetaLetterIndex n nA b) hL hQ hs
  have h2 := ringHomOfAlgHom_algHomOfRingHomWithDefault D.hasSameElements_base (D.compatible_of_mem_level h1) Q
  exact ⟨h2, h2 ▸ h1⟩

theorem ringHomOfAlgHom_automorphismMap {b : Bool} {t : Fin n} {Q : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω} {L : ℕ} (hL : L < 31)
    (hQ : ringHomOfAlgHom D.hasSameElements_base Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (L+1))) :
    ringHomOfAlgHom D.hasSameElements_base (D.familyAction b t Q) = D.m (phiLetterIndex n nA b t) (fun _ => 0) (ringHomOfAlgHom D.hasSameElements_base Q) ∧
      ringHomOfAlgHom D.hasSameElements_base (D.familyAction b t Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j L) := by
  have h1 := D.letterMap_mem_atlasLevel_of_mem_succ (phiLetterIndex n nA b t) hL hQ (s := fun _ => 0) (fun i => by simp)
  have h2 := ringHomOfAlgHom_algHomOfRingHomWithDefault D.hasSameElements_base (D.compatible_of_mem_level h1) Q
  exact ⟨h2, h2 ▸ h1⟩

theorem ringHomOfAlgHom_axisMap {l : Fin nA} {c : Ω} {Q : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω} {L : ℕ} (hL : L < 31)
    (hQ : ringHomOfAlgHom D.hasSameElements_base Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (L+1))) (hc : ‖c‖₊ ≤ D.ρ) :
    ringHomOfAlgHom D.hasSameElements_base (D.extraLetterAction l c Q) = D.m (letterIndex n nA l) (fun _ => c) (ringHomOfAlgHom D.hasSameElements_base Q) ∧
      ringHomOfAlgHom D.hasSameElements_base (D.extraLetterAction l c Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j L) := by
  have h1 := D.letterMap_mem_atlasLevel_of_mem_succ (letterIndex n nA l) hL hQ (s := fun _ => c) (fun i => hc)
  have h2 := ringHomOfAlgHom_algHomOfRingHomWithDefault D.hasSameElements_base (D.compatible_of_mem_level h1) Q
  exact ⟨h2, h2 ▸ h1⟩

theorem level_succ_subset (l : ℕ) : D.level (l+1) ⊆ D.level l := fun Q hQ =>
  D.atlasLevel_subset_of_le (by omega) hQ

theorem letterMaps_mem_level_of_mem_level_succ : ∀ l < 6, ∀ Q ∈ D.level (l+1), (∀ b s, (∀ i, ‖s i‖₊ ≤ D.ρ) → D.thetaAction b s Q ∈ D.level l) ∧
    (∀ b t, D.familyAction b t Q ∈ D.level l) ∧ ∀ l' c, ‖c‖₊ ≤ D.ρ → D.extraLetterAction l' c Q ∈ D.level l := by
  intro l hl Q hQ
  have hQ' : ringHomOfAlgHom D.hasSameElements_base Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j ((5 * l + 4) + 1)) := by
    have e : 5 * (l + 1) = (5 * l + 4) + 1 := by ring
    have := hQ; simp only [level, Set.mem_ofPred_eq, e] at this; exact this
  have hL : 5 * l + 4 < 31 := by omega
  have hm : 5 * l ≤ 5 * l + 4 := by omega
  refine ⟨fun b s hs => ?_, fun b t => ?_, fun l' c hc => ?_⟩
  · exact D.atlasLevel_subset_of_le hm (D.ringHomOfAlgHom_shiftMap hL hQ' hs).2
  · exact D.atlasLevel_subset_of_le hm (D.ringHomOfAlgHom_automorphismMap hL hQ').2
  · exact D.atlasLevel_subset_of_le hm (D.ringHomOfAlgHom_axisMap hL hQ' hc).2

end ChartTower
end Desingularization.LogResolution.PushedBall.ChartPointTower
