import Desingularization.SemistableReduction.LevelModels.StableIdeals.GoodLocus.LogCoordinateDeterminant
import Desingularization.SemistableReduction.LevelModels.StableIdeals.GoodLocus.SemistableCoordinates
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLocus.GoodBelowUnitRadius
import Desingularization.SemistableReduction.LocalDominatingModels.PrincipalIdealPullbacks
import Desingularization.SemistableReduction.FamilyLocalUniformization.PositiveCharacteristicResolution.LogBlowupsAndTaylorMaps
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.EmbeddedLocalUniformization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrders
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.ChainPresentations
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LogBlowupOfToricResolution
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BallFamilies Desingularization.Families Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.NormalCrossings
universe u

theorem exists_mem_left_of_forall₂ {α β : Type*} {r : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ r l₁ l₂) {b : β}
    (hb : b ∈ l₂) : ∃ a ∈ l₁, r a b := by
  induction h with
  | nil => cases hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hr⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

theorem mem_monomials_of_le {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {ϖ m : K} {R₁ S : Subalgebra kk K} (hle : R₁ ≤ S)
    (h : m ∈ Desingularization.LogRegularModels.monomials (Desingularization.SemistableReduction.Cubes.principalIdeal ϖ) R₁) : m ∈ Desingularization.LogRegularModels.monomials (Desingularization.SemistableReduction.Cubes.principalIdeal ϖ) S := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨hp, n, hn⟩ := h3 (Submodule.subset_span rfl : ϖ ∈ Desingularization.SemistableReduction.Cubes.principalIdeal ϖ R₁)
  obtain ⟨r₁, hr₁⟩ := Submodule.mem_span_singleton.1 hn
  refine ⟨hle h1, h2, fun f hf => ?_⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
  refine ⟨S.mul_mem r.2 (hle hp), n, Submodule.mem_span_singleton.2 ⟨⟨(r : K) ^ n * r₁, S.mul_mem (S.pow_mem r.2 n) (hle r₁.2)⟩, ?_⟩⟩
  show (r : K) ^ n * r₁ * m = ((r : K) * ϖ) ^ n
  rw [mul_pow, ← hr₁, mul_assoc]
  rfl

theorem exists_e_eq_div_prod_pow {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {R : Subalgebra kk K} {πR : Set K} (c : Desingularization.LogRegularModels.LogCoordinates R πR) (i : Fin c.r) :
    ∃ a ∈ c.Q, ∃ b ∈ c.Q, (c.e i : K) = ((∏ j, c.e j ^ a j : Kˣ) : K) / ((∏ j, c.e j ^ b j : Kˣ) : K) := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Desingularization.SemistableReduction.BallFamilies.LogSubmersiveTaylorSubstitution.exists_sub_eq_of_closure_eq_top c.Q c.gen (Pi.single i 1)
  refine ⟨a, ha, b, hb, ?_⟩
  have h1 : (∏ j, c.e j ^ (Pi.single i (1 : ℤ) : Fin c.r → ℤ) j) = c.e i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  have h2 : (∏ j, c.e j ^ (a - b) j) = (∏ j, c.e j ^ a j) * (∏ j, c.e j ^ b j)⁻¹ := by
    simp [Pi.sub_apply, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [div_eq_mul_inv, ← Units.val_inv_eq_inv_val, ← Units.val_mul, ← h2, ← hab, h1]

theorem unitRadiusOfVerticalOverGood_of_charP (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.UnitRadiusOfVerticalOverGood g := by
  intro hpts A L B s 𝔨 hM hRef I F' c' hπ' fx hX hIL htor hOG m' hm' S hS hv q hq' hT
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hCoeffSpan := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties kk p 0 hE
  have hVar := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  obtain ⟨m, hm, hAt⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_mem_left_of_forall₂ hIL.lifts hm'
  have hq := hq'
  rw [hAt S hS] at hq
  obtain ⟨i, hqi, R₁, hR₁, hd₁⟩ := hq
  have hR₁X : R₁ ∈ B.F.X := (m.chart i).2.1 hR₁
  have hq₁ : q ∈ m.presAt R₁ := ⟨i, hqi, R₁, hR₁, ⟨le_rfl, subset_rfl⟩⟩
  have hpR₁ : L.formUniformizer ∈ R₁ :=
    ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk).at_pt (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self hVar B.F.var) B.F.idl hR₁X).1 (by rw [B.hπ]; exact Submodule.subset_span rfl)
  have hv₁ : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits R₁ := ⟨hpR₁, fun hu => hv.2 ⟨hd₁.1 hu.1, hu.2.1, hd₁.1 hu.2.2⟩⟩
  have hT₁ : Desingularization.LogRegularModels.IsUnitIn R₁ q.T := by
    rcases B.c.rad m hm i with h0 | hmono
    · exact absurd (hqi ▸ h0) hT.2.1
    · have hTR : q.T ∈ R₁ := hqi ▸ (hmono R₁ hR₁).1
      by_contra hn
      exact (hd₁.2 ⟨hTR, hn⟩).2 hT
  obtain ⟨R₀, hR₀, hd₀⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodBelowOfUnitRadius_of_valuedGround g hpts A L B s hM R₁ hR₁X hv₁ m hm q hq₁ hT₁
  obtain ⟨R, hR, hvR, hSR⟩ := hOG S hS hv R₀ hR₀ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.dominates_of_dominates_of_dominates hd₁ hd₀)
  have hss : Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt L.formUniformizer S := by rw [hSR]; exact (hRef.ss R hR hvR).2
  obtain ⟨c, j₀, hj⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_logCoord_with_uniformizer_of_semistable hss hv
  have hπ₁ : Desingularization.LogRegularModels.pullback B.F.X B.F.π R₁ = Desingularization.SemistableReduction.Cubes.principalIdeal L.formUniformizer R₁ := by
    rw [B.hπ]; exact Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices.pullback_principalIdeal hR₁X ⟨le_rfl, subset_rfl⟩ L.formUniformizer
  have hπS : Desingularization.LogRegularModels.pullback F'.X F'.π S = Desingularization.SemistableReduction.Cubes.principalIdeal L.formUniformizer S := by
    rw [hπ']; exact Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices.pullback_principalIdeal hS ⟨le_rfl, subset_rfl⟩ L.formUniformizer
  have hU₁ := B.unitV m hm R₁ hR₁X hv₁ q hq₁ hT₁
  unfold Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.IsRelativelyLogSubmersive at hU₁ ⊢
  rw [hπ₁] at hU₁
  rw [hπS, htor]
  obtain ⟨c₁, i₀, a, hi₀, hdet⟩ := hU₁
  have hpS : L.formUniformizer ∈ S := hd₁.1 hpR₁
  have hPt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint S := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.isPoint_of_mem F'.var hS
  have hPt₁ : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R₁ := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.isPoint_of_mem B.F.var hR₁X
  have hkt : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs B.c.tor.τ (S : Set L.formField) := htor ▸ (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations kk p 0 hE).keeps_sp c'.isTor F'.inv _ hS
  have hkq : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs q.τ (S : Set L.formField) := (Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.ChainFamilyProperties.preservesCoeffs_of_mem_presAt (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk) hVar
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties kk p 0 hE) F'.var subset_rfl m' hS hq').1
  have htϖ : B.c.tor.τ L.formUniformizer = C L.formUniformizer := B.fixes_uniformizer.1
  have hqϖ : q.τ L.formUniformizer = C L.formUniformizer := hqi ▸ B.fixes_uniformizer.2 m hm i
  have hπR : ∀ T : Subalgebra kk L.formField, L.formUniformizer ∈ T → Desingularization.SemistableReduction.Cubes.principalIdeal L.formUniformizer T ⊆ (T : Set L.formField) := by
    intro T hT f hf
    obtain ⟨r, hr, rfl⟩ := Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices.mem_spanIn_singleton_iff.1 hf
    exact T.mul_mem hr hT
  have hne : ∃ f ∈ Desingularization.SemistableReduction.Cubes.principalIdeal L.formUniformizer S, f ≠ 0 :=
    ⟨L.formUniformizer, Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices.mem_spanIn_singleton_iff.2 ⟨1, one_mem _, (one_mul _).symm⟩, L.formUniformizer_ne_zero_of_form⟩
  obtain ⟨τ, hτ, hτm⟩ := hCoeffSpan.word_hom [B.c.tor, q]
  have hkw : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs (Desingularization.SemistableReduction.BallPresentations.composeList [B.c.tor, q]).τ (S : Set L.formField) := hCoeffSpan.word_keeps _ S.zero_mem (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h <;> rw [h]
    exacts [hkt, hkq])
  have hkR : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs τ (S : Set L.formField) := fun f hf d => by rw [hτ]; exact hkw f hf d
  have hfix : τ L.formUniformizer = C L.formUniformizer := by rw [hτ]; exact Desingularization.SemistableReduction.LevelSubrings.UnitDeterminants.word_pair_expand_eq_C B.c.tor q L.formUniformizer htϖ hqϖ
  have hbd : ∀ f ∈ Desingularization.SemistableReduction.Cubes.principalIdeal L.formUniformizer S, Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (Desingularization.LogRegularModels.radical S (Desingularization.SemistableReduction.Cubes.principalIdeal L.formUniformizer S)) (τ f) := by
    intro f hf d
    obtain ⟨r, hr, rfl⟩ := Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices.mem_spanIn_singleton_iff.1 hf
    rw [map_mul, hfix, mul_comm, coeff_C_mul, mul_comm]
    exact Desingularization.SemistableReduction.LevelSubrings.UnitDeterminants.subset_rad (hπR S hpS) (Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices.mem_spanIn_singleton_iff.2 ⟨_, hkR r hr d, rfl⟩)
  let x : ({i : Fin c₁.r // i ≠ i₀} ⊕ Fin c₁.c ⊕ Fin c₁.d) → L.formField :=
    Sum.elim (fun i => (c₁.e i.1 : L.formField)) (Sum.elim c₁.y c₁.W)
  let ε : ({i : Fin c₁.r // i ≠ i₀} ⊕ Fin c₁.c ⊕ Fin c₁.d) → Bool := Sum.elim (fun _ => true) (fun _ => false)
  have hx : ∀ n, if ε n then ∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.SemistableReduction.Cubes.principalIdeal L.formUniformizer) S, ∃ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.SemistableReduction.Cubes.principalIdeal L.formUniformizer) S, x n = m / m' else x n ∈ S := by
    have hMonoidMonomialsAreMonomial := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.monoidMonomialsAreMonomial kk p 0 hE
    rintro (n | n | n)
    · obtain ⟨b, hb, b', hb', he⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_e_eq_div_prod_pow c₁ n.1
      exact ⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_monomials_of_le hd₁.1 (hMonoidMonomialsAreMonomial L.formField (Desingularization.SemistableReduction.Cubes.principalIdeal L.formUniformizer) R₁ hPt₁ (hπR R₁ hpR₁) c₁ b hb).1,
        _, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_monomials_of_le hd₁.1 (hMonoidMonomialsAreMonomial L.formField (Desingularization.SemistableReduction.Cubes.principalIdeal L.formUniformizer) R₁ hPt₁ (hπR R₁ hpR₁) c₁ b' hb').1, he⟩
    · exact hd₁.1 (Desingularization.SemistableReduction.BallFamilies.LogSubmersiveTaylorSubstitution.regularCoords_mem c₁ n)
    · exact hd₁.1 (Desingularization.SemistableReduction.BallFamilies.LogSubmersiveTaylorSubstitution.residueCoords_mem c₁ n)
  have hcard : Fintype.card ({i : Fin c₁.r // i ≠ i₀} ⊕ Fin c₁.c ⊕ Fin c₁.d) + 1 = c.r + c.c + c.d := by
    have hdim : c₁.r + c₁.c + c₁.d = c.r + c.c + c.d := by
      have := c₁.dim.symm.trans c.dim
      exact_mod_cast this
    have hcr : 0 < c₁.r := lt_of_le_of_lt (Nat.zero_le _) i₀.2
    have h1 : Fintype.card {i : Fin c₁.r // i ≠ i₀} = c₁.r - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    rw [Fintype.card_sum, Fintype.card_sum, h1, Fintype.card_fin, Fintype.card_fin]
    omega
  have hMat : (Matrix.of fun n l => coeff (Finsupp.single (a l) 1) (if ε n then C (x n)⁻¹ * τ (x n) else τ (x n))) =
      (Matrix.of fun n l => coeff (Finsupp.single (a l) 1)
        (Sum.elim (fun i : {i : Fin c₁.r // i ≠ i₀} => C ((c₁.e i.1 : L.formField)⁻¹) * (Desingularization.SemistableReduction.BallPresentations.composeList [B.c.tor, q]).τ (c₁.e i.1))
          (Sum.elim (fun i => (Desingularization.SemistableReduction.BallPresentations.composeList [B.c.tor, q]).τ (c₁.y i)) (fun i => (Desingularization.SemistableReduction.BallPresentations.composeList [B.c.tor, q]).τ (c₁.W i))) n)) := by
    ext n l
    rcases n with n | n | n <;> simp [x, ε, hτ]
  obtain ⟨a', ha'⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_isUnitIn_det_coeff_logCoord hCoeffSpan (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.deformationExtensionProperties kk p 0 hE) (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties kk p 0 hE)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.logCoordSeparatingTranscendenceBasis kk p 0 hE) (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.existsUniqueTaylorMapAtPoint kk p 0 hE) (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.monoidMonomialsAreMonomial kk p 0 hE)
    (Desingularization.SemistableReduction.Cubes.principalIdeal L.formUniformizer) L.formUniformizer S (Desingularization.SemistableReduction.BallPresentations.composeList [B.c.tor, q]) τ x ε a hPt (hπR S hpS) hne hτ hτm hkR hbd hfix c j₀ hj hcard hx
    (by rw [hMat]; exact ⟨hd₁.1 hdet.1, hdet.2.1, hd₁.1 hdet.2.2⟩)
  exact ⟨c, j₀, a', hj, ha'⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
