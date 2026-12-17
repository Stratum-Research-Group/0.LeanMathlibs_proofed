import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.MapToExtensionField
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JouanolouTrick
universe u

namespace JouanolouTrick
section
variable {Λ K K₁ : Type u} [CommRing Λ] [Field K] [Field K₁] [Algebra Λ K] [Algebra K K₁] [Algebra Λ K₁]
  [IsScalarTower Λ K K₁] {jj M : ℕ}

theorem unitCombination_mem_piece (G : TorusGrading Λ K jj) (G₁ : TorusGrading Λ K₁ jj) (s : Fin (M + 1) → K) (z : Fin M → K₁)
    (wt : Fin (M + 1) → Fin jj → ℤ) (hs : ∀ i, s i ∈ G.pc (wt i))
    (hup : ∀ (l : Fin jj → ℤ) (f : K), f ∈ G.pc l → algebraMap K K₁ f ∈ G₁.pc l)
    (hz : ∀ i, z i ∈ G₁.pc (wt 0 - wt i.succ)) (i : Fin (M + 1)) : unitCombination s z i ∈ G₁.pc (-wt i) := by
  have hinv0 : (algebraMap K K₁ (s 0))⁻¹ ∈ G₁.pc (-wt 0) := G₁.inv _ _ (hup _ _ (hs 0))
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [unitCombination, Fin.cases_zero]
    rw [div_eq_mul_inv]
    have h1 : (1 - ∑ i, z i * algebraMap K K₁ (s i.succ / s 0)) ∈ G₁.pc 0 := by
      refine Submodule.sub_mem _ G₁.one (Submodule.sum_mem _ fun i _ => ?_)
      have h := G₁.mul _ _ _ _ (hz i) (hup _ _ (G.mul _ _ _ _ (hs i.succ) (G.inv _ _ (hs 0))))
      have hw : wt 0 - wt i.succ + (wt i.succ + -wt 0) = 0 := by abel
      rw [hw] at h
      rwa [div_eq_mul_inv]
    have h2 := G₁.mul _ _ _ _ h1 hinv0
    rwa [zero_add] at h2
  · simp only [unitCombination, Fin.cases_succ]
    rw [div_eq_mul_inv]
    have h := G₁.mul _ _ _ _ (hz i) hinv0
    have hw : wt 0 - wt i.succ + -wt 0 = -wt i.succ := by abel
    rwa [hw] at h

theorem affineTorsorCoord_mem_piece (G : TorusGrading Λ K jj) (G₁ : TorusGrading Λ K₁ jj) (s : Fin (M + 1) → K) (z : Fin M → K₁)
    (wt : Fin (M + 1) → Fin jj → ℤ) (hs : ∀ i, s i ∈ G.pc (wt i))
    (hup : ∀ (l : Fin jj → ℤ) (f : K), f ∈ G.pc l → algebraMap K K₁ f ∈ G₁.pc l)
    (hz : ∀ i, z i ∈ G₁.pc (wt 0 - wt i.succ)) (i a : Fin (M + 1)) : affineTorsorCoord s z i a ∈ G₁.pc (wt a - wt i) := by
  have h := G₁.mul _ _ _ _ (unitCombination_mem_piece G G₁ s z wt hs hup hz i) (hup _ _ (hs a))
  have hw : -wt i + wt a = wt a - wt i := by abel
  rw [hw] at h; exact h
end
end JouanolouTrick

theorem jouanolouTrickNoetherian_of_affineTorsorProperties (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] (hB : ChartAxioms Λ) (hGr : GradingProperties Λ) (hV : VarietyProperties Λ)
    (hI : IdealSheafProperties Λ) (hG : GradingExtendsToPurelyTranscendental Λ) (hA : AffineTorsorCoordsAlgebraicIndependent Λ) (hC : AffineTorsorChartSpecEqPreimage Λ) (hP : AffineTorsorIsAffine Λ) (hO : AffineTorsorSurjective Λ)
    (hS : AffineTorsorPullbackSnc Λ) : JouanolouTrickNoetherian Λ := by
  unfold JouanolouTrickNoetherian JouanolouTrick
  intro K _ _ _ jj F ⟨Q⟩ hsnc
  classical
  let P := MvPolynomial (Fin Q.M) K
  let K₁ := FractionRing P
  have : FaithfulSMul Λ K₁ := (faithfulSMul_iff_algebraMap_injective Λ K₁).2 (by
    rw [IsScalarTower.algebraMap_eq Λ K K₁]
    exact (algebraMap K K₁).injective.comp (FaithfulSMul.algebraMap_injective Λ K))
  let z : Fin Q.M → K₁ := fun i => algebraMap P K₁ (MvPolynomial.X i)
  have hz : AlgebraicIndependent K z :=
    (MvPolynomial.algebraicIndependent_X (Fin Q.M) K).map' (f := IsScalarTower.toAlgHom K P K₁)
      (IsFractionRing.injective P K₁)
  have hadj : IntermediateField.adjoin K (Set.range z) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors P) x
    have hmem : ∀ p : P, algebraMap P K₁ p ∈ IntermediateField.adjoin K (Set.range z) := by
      intro p
      apply IntermediateField.algebra_adjoin_le_adjoin
      have : algebraMap P K₁ p = MvPolynomial.aeval z p := by
        induction p using MvPolynomial.induction_on with
        | C c => simp [P]; rfl
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp => simp [hp, z]
      rw [this]
      exact (Algebra.adjoin_range_eq_range_aeval K z).symm ▸ ⟨p, rfl⟩
    show IsLocalization.mk' K₁ a b ∈ _
    rw [IsFractionRing.mk'_eq_div]
    exact IntermediateField.div_mem _ (hmem a) (hmem b)
  choose wt hwt using Q.hom
  obtain ⟨G₁, hup, hzw⟩ := hG K jj F.G K₁ Q.M z (fun i => wt 0 - wt i.succ) hz hadj
  obtain ⟨A₁, hA₁c, hA₁⟩ := hP K jj F Q K₁ z hz hadj
  obtain ⟨hover1, hover2⟩ := hO K jj F Q K₁ z hz hadj
  have hsnc' : ∀ R ∈ F.X, IsStrictNormalCrossingsPrincipal F.π R := fun R hR => isStrictNormalCrossingsPrincipal_congr (hI.pull_self F.var F.idl hR) (hsnc R hR)
  have hupInv : ∀ A : Subalgebra Λ K, F.G.IsHomogeneous A → G₁.IsHomogeneous (mapToExtensionField (K' := K₁) A) := by
    intro A hA y hy
    obtain ⟨x, hx, rfl⟩ := JouanolouTrick.mem_mapToExtensionField.1 hy
    have hx' := hA (show x ∈ Subalgebra.toSubmodule A from hx)
    refine Submodule.iSup_induction _ (motive := fun x =>
      algebraMap K K₁ x ∈ ⨆ l, G₁.pc l ⊓ Subalgebra.toSubmodule (mapToExtensionField (K' := K₁) A)) hx'
      (fun l x hx => ?_) (by simp) (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    rw [Submodule.mem_inf] at hx
    exact Submodule.mem_iSup_of_mem l (Submodule.mem_inf.2 ⟨hup l x hx.1, JouanolouTrick.mem_mapToExtensionField.2 ⟨x, hx.2, rfl⟩⟩)
  have hloc : ∀ R₁ ∈ affineTorsorSpace F.X Q.s z, ∃ (B₁ : Subalgebra Λ K₁) (S : Set K), IsNormalAffineChart B₁ ∧ G₁.IsHomogeneous B₁ ∧
      R₁ ∈ spec B₁ ∧ spec B₁ ⊆ affineTorsorSpace F.X Q.s z ∧ (∀ f ∈ S, f ∈ F.G.pc 0) ∧ (∃ f ∈ S, f ≠ 0) ∧
      IsGeneratedOn B₁ (pullToExtension F.X F.π) (algebraMap K K₁ '' S) := by
    intro R₁ hR₁
    obtain ⟨b, Ab, hAbc, hAbeq, hR₁b⟩ := hR₁
    obtain ⟨Ach, _, hAchi, hAcheq⟩ := Q.aff b
    have hAbi : F.G.IsHomogeneous Ab := by rw [eq_of_spec_eq hB (hAbeq.trans hAcheq.symm)]; exact hAchi
    have hR₁loc : IsLocalSubalgebra R₁ := (hB.spec_iff.1 hR₁b).1
    have hAbR₁ : ∀ x ∈ Ab, algebraMap K K₁ x ∈ R₁ := fun x hx => CubeExtension.le_of_mem_spec hR₁b
      (Algebra.subset_adjoin (Or.inl (JouanolouTrick.mem_mapToExtensionField.2 ⟨x, hx, rfl⟩)))
    obtain ⟨R, ⟨hRAb, hd⟩, _⟩ := hB.centre (isLocalSubalgebra_comapBase hR₁loc) (le_comapBase_iff.2 hAbR₁)
    have hRX : R ∈ F.X := by have h := hRAb; rw [hAbeq] at h; exact h.1
    obtain ⟨A, hAc, hAi, hRA, hAX, S, hSA, hS0, hSg⟩ := F.πdeg0 R hRX
    obtain ⟨f, _, g, hgAb, _, ⟨lg, hglg⟩, _, hgU, hfg, _⟩ := hGr.refine hAc hAbc hAi hAbi hRA hRAb
    obtain ⟨hCc, _⟩ := hC K jj F Q K₁ z hz hadj b Ab hAbc hAbeq
    have hgC : algebraMap K K₁ g ∈ affineTorsorChart Ab Q.s z b :=
      Algebra.subset_adjoin (Or.inl (JouanolouTrick.mem_mapToExtensionField.2 ⟨g, hgAb, rfl⟩))
    have hg0 : algebraMap K K₁ g ≠ 0 := (map_ne_zero _).2 hgU.2.1
    obtain ⟨hB₁c, hB₁eq⟩ := hB.away_chart hCc hgC hg0
    have hCi : G₁.IsHomogeneous (affineTorsorChart Ab Q.s z b) := hGr.adjoin (hupInv Ab hAbi) (by
      rintro _ ⟨i, rfl⟩; exact ⟨_, JouanolouTrick.affineTorsorCoord_mem_piece F.G G₁ Q.s z wt hwt hup hzw _ b⟩)
    have hB₁i : G₁.IsHomogeneous (away (affineTorsorChart Ab Q.s z b) (algebraMap K K₁ g)) := hGr.adjoin hCi (by
      intro x hx; rw [Set.mem_singleton_iff] at hx; rw [hx]; exact ⟨-lg, G₁.inv _ _ (hup lg g hglg)⟩)
    have hR₁B : R₁ ∈ spec (away (affineTorsorChart Ab Q.s z b) (algebraMap K K₁ g)) := by
      rw [hB₁eq]
      refine ⟨hR₁b, hd.1 hgU.1, hg0, ?_⟩
      rw [← map_inv₀]; exact hd.1 hgU.2.2
    have hB₁X : spec (away (affineTorsorChart Ab Q.s z b) (algebraMap K K₁ g)) ⊆ affineTorsorSpace F.X Q.s z := by
      rw [hB₁eq]; intro R' hR'; exact ⟨b, Ab, hAbc, hAbeq, hR'.1⟩
    have hAB₁ : ∀ R' ∈ spec (away (affineTorsorChart Ab Q.s z b) (algebraMap K K₁ g)), ∀ x ∈ A, algebraMap K K₁ x ∈ R' := by
      intro R' hR' x hx
      have hxf : x ∈ away A f := Algebra.subset_adjoin (Or.inl hx)
      rw [hfg, hB.mem_away hgAb hgU.2.1] at hxf
      obtain ⟨n, hn⟩ := hxf
      have h1 : algebraMap K K₁ (g ^ n * x) ∈ away (affineTorsorChart Ab Q.s z b) (algebraMap K K₁ g) :=
        Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl (JouanolouTrick.mem_mapToExtensionField.2 ⟨_, hn, rfl⟩))))
      have h2 : (algebraMap K K₁ g)⁻¹ ∈ away (affineTorsorChart Ab Q.s z b) (algebraMap K K₁ g) :=
        Algebra.subset_adjoin (Or.inr rfl)
      have h3 : algebraMap K K₁ x = algebraMap K K₁ (g ^ n * x) * ((algebraMap K K₁ g)⁻¹) ^ n := by
        rw [map_mul, map_pow, inv_pow, mul_comm (_ ^ n) _, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hg0), mul_one]
      rw [h3]
      exact CubeExtension.le_of_mem_spec hR' (Subalgebra.mul_mem _ h1 (Subalgebra.pow_mem _ h2 n))
    refine ⟨away (affineTorsorChart Ab Q.s z b) (algebraMap K K₁ g), S, hB₁c, hB₁i, hR₁B, hB₁X, hS0, ?_, ?_, ?_⟩
    · obtain ⟨S', _, _, ⟨f, hfS', hf0⟩, hS'g⟩ := F.idl A hAc hAX
      by_contra hne
      push Not at hne
      have hf : f ∈ F.π R := by rw [hS'g R hRA]; exact Submodule.subset_span hfS'
      rw [hSg R hRA] at hf
      apply hf0
      have hbot : Submodule.span R S = ⊥ := by
        rw [Submodule.span_eq_bot]; exact hne
      have hf' : f ∈ Submodule.span R S := hf
      rw [hbot] at hf'; simpa using hf'
    · rintro _ ⟨s, hs, rfl⟩
      show algebraMap K K₁ s ∈ away (affineTorsorChart Ab Q.s z b) (algebraMap K K₁ g)
      rw [hB.mem_local]
      intro R' hR'
      exact hAB₁ R' hR' s (hSA hs)
    · intro R' hR'
      have hR'X := hB₁X hR'
      have hR'A := hAB₁ R' hR'
      have hR'loc : IsLocalSubalgebra R' := (hB.spec_iff.1 hR').1
      have hin : ∀ R'' ∈ F.X, Dominates (comapBase R') R'' → R'' ∈ spec A := fun R'' h1 h2 =>
        mem_spec_of_dominates hB hV F.var hAX h1 hR'loc h2 hR'A
      show ((Submodule.span R' _ : Submodule R' K₁) : Set K₁) = ((Submodule.span R' _ : Submodule R' K₁) : Set K₁)
      congr 1
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨f, ⟨R'', hR''X, hd'', hf⟩, rfl⟩
        rw [hSg R'' (hin R'' hR''X hd'')] at hf
        exact CubeExtension.algebraMap_mem_spanIn_image (K' := K₁) (R' := R') (fun a ha => hd''.1 ha) hf
      · rw [Submodule.span_le]
        rintro _ ⟨s, hs, rfl⟩
        obtain ⟨R'', hR''X, hd''⟩ := hover1 R' hR'X
        apply Submodule.subset_span
        refine ⟨s, ⟨R'', hR''X, hd'', ?_⟩, rfl⟩
        rw [hSg R'' (hin R'' hR''X hd'')]
        exact Submodule.subset_span hs
  have hvar : IsNormalVariety (spec A₁) := hV.spec_var hA₁c
  have hidl : IsCoherentIdeal (spec A₁) (pullToExtension F.X F.π) := hI.loc (fun R₁ hR₁ => by
    obtain ⟨B₁, S, hBc, _, hR₁B, _, _, ⟨f, hfS, hf0⟩, hgen⟩ := hloc R₁ (hA₁ ▸ hR₁)
    exact ⟨B₁, _, hBc, hR₁B, hgen, algebraMap K K₁ f, ⟨f, hfS, rfl⟩, (map_ne_zero _).2 hf0⟩)
  have hπinv : G₁.IsHomogeneousIdeal (spec A₁) (pullToExtension F.X F.π) := hI.inv_loc (fun R₁ hR₁ => by
    obtain ⟨B₁, S, hBc, hBi, hR₁B, _, hS0, _, hgen⟩ := hloc R₁ (hA₁ ▸ hR₁)
    refine ⟨B₁, _, hBc, hBi, hR₁B, hgen, ?_⟩
    rintro _ ⟨f, hf, rfl⟩; exact ⟨0, hup 0 f (hS0 f hf)⟩)
  let F₁ : EquivariantBoundaryVariety Λ K₁ jj :=
    { X := spec A₁, G := G₁, π := pullToExtension F.X F.π, var := hvar,
      inv := fun R hR => by
        obtain ⟨B₁, _, hBc, hBi, hR₁B, hBX, _⟩ := hloc R (hA₁ ▸ hR)
        exact ⟨B₁, hBc, hBi, hR₁B, by rw [hA₁]; exact hBX⟩,
      idl := hidl, πinv := hπinv,
      reg := fun R₁ hR₁ _ => by
        obtain ⟨C, _⟩ := (hS K jj F Q K₁ z hz hadj hsnc' R₁ (hA₁ ▸ hR₁)).1
        exact ⟨C⟩,
      p := F.p, p_prime := F.p_prime, p_nonunit := F.p_nonunit,
      pπ := by
        intro R₁ hR₁
        obtain ⟨R, hR, hd⟩ := hover1 R₁ (hA₁ ▸ hR₁)
        apply Submodule.subset_span
        exact ⟨(F.p : K), ⟨R, hR, hd, F.pπ R hR⟩, map_natCast _ _⟩
      πdeg0 := by
        intro R₁ hR₁
        obtain ⟨B₁, S, hBc, hBi, hR₁B, hBX, hS0, _, hgen⟩ := hloc R₁ (hA₁ ▸ hR₁)
        refine ⟨B₁, hBc, hBi, hR₁B, by rw [hA₁]; exact hBX, algebraMap K K₁ '' S, hgen.1, ?_, hgen.2⟩
        rintro _ ⟨f, hf, rfl⟩; exact hup 0 f (hS0 f hf) }
  refine ⟨K₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, F₁, A₁, hA₁c, rfl,
    ?_, ?_, rfl, ?_, fun l f hf => hup l f hf, ?_⟩
  · refine ⟨fun R₁ hR₁ => hover1 R₁ (hA₁ ▸ hR₁), fun R hR => ?_⟩
    obtain ⟨R₁, hR₁, hd⟩ := hover2 R hR
    exact ⟨R₁, by show R₁ ∈ spec A₁; rw [hA₁]; exact hR₁, hd⟩
  · intro R₁ hR₁
    have hR₁' : R₁ ∈ affineTorsorSpace F.X Q.s z := by rw [← hA₁]; exact hR₁
    obtain ⟨a, A, hAc, hAeq, hR₁A⟩ := hR₁'
    obtain ⟨Ach, _, hAchi, hAcheq⟩ := Q.aff a
    have hAA : A = Ach := eq_of_spec_eq hB (hAeq.trans hAcheq.symm)
    subst hAA
    obtain ⟨_, hJeq⟩ := hC K jj F Q K₁ z hz hadj a A hAc hAeq
    let zz : Fin (0 + Q.M) → K₁ := fun i => affineTorsorFiberCoords Q.s z a (Fin.cast (Nat.zero_add _) i)
    have hset : ((mapToExtensionField (K' := K₁) A : Set K₁) ∪ Set.range zz ∪
        {x | ∃ i : Fin 0, x = (zz (Fin.castAdd Q.M i))⁻¹}) =
        (mapToExtensionField (K' := K₁) A : Set K₁) ∪ Set.range (affineTorsorFiberCoords Q.s z a) := by
      have h1 : {x | ∃ i : Fin 0, x = (zz (Fin.castAdd Q.M i))⁻¹} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨i, _⟩; exact i.elim0
      have h2 : Set.range zz = Set.range (affineTorsorFiberCoords Q.s z a) := by
        ext x; constructor
        · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨Fin.cast (Nat.zero_add _).symm i, by simp [zz]⟩
      rw [h1, Set.union_empty, h2]
    refine ⟨A, 0, Q.M, zz, hAc, hAchi, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hAeq]; exact fun R h => h.1
    · exact (hA K K₁ Q.M Q.s z Q.ne hz a).comp _ (Fin.cast_injective _)
    · intro i
      exact ⟨_, JouanolouTrick.affineTorsorCoord_mem_piece F.G G₁ Q.s z wt hwt hup hzw _ a⟩
    · rw [hset]; exact hR₁A
    · rw [hset]
      show spec (affineTorsorChart A Q.s z a) = _
      rw [hJeq]
      show _ = {R'' | R'' ∈ spec A₁ ∧ _}
      rw [hA₁]
  · intro R₁ hR₁
    show pullback (spec A₁) (pullToExtension F.X F.π) R₁ = pullToExtension F.X (pullback F.X F.π) R₁
    rw [hI.pull_self hvar hidl hR₁, pullToExtension_pullback hI F.var F.idl]
  · intro R₁ hR₁
    show IsStrictNormalCrossingsPrincipal (pullback (spec A₁) (pullToExtension F.X F.π)) R₁
    exact isStrictNormalCrossingsPrincipal_congr (hI.pull_self hvar hidl hR₁).symm
      (hS K jj F Q K₁ z hz hadj hsnc' R₁ (by rw [← hA₁]; exact hR₁))

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
