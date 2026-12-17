import Foliation.AllRanks.Global.Stages.FinishedEquivalence

noncomputable section

universe u v

namespace Foliation.AllRanks.Global.Stages

open Resolution

section ops
variable {M : Type*} [CommRing M]

def SameOperatorSets (Δ1 Δ2 : DerivationDatum M) (G1 : Set (Fin Δ1.rank → M)) (G2 : Set (Fin Δ2.rank → M)) : Prop :=
  (∀ θ ∈ G1, ∃ θ' ∈ G2, ∀ f, Δ2.action θ' f = Δ1.action θ f) ∧
  (∀ θ' ∈ G2, ∃ θ ∈ G1, ∀ f, Δ1.action θ f = Δ2.action θ' f)

def SameOperators (Δ1 Δ2 : DerivationDatum M) : Prop :=
  (∀ η : Fin Δ1.rank → M, ∃ η' : Fin Δ2.rank → M, ∀ f, Δ2.action η' f = Δ1.action η f) ∧
  (∀ η' : Fin Δ2.rank → M, ∃ η : Fin Δ1.rank → M, ∀ f, Δ1.action η f = Δ2.action η' f)

variable {Δ1 Δ2 : DerivationDatum M}

theorem sameOperatorSets_G (h : SameOperators Δ1 Δ2) (xs : List M) : SameOperatorSets Δ1 Δ2 (Δ1.fieldsVanishingOn xs) (Δ2.fieldsVanishingOn xs) := by
  constructor
  · intro θ hθ
    obtain ⟨θ', h'⟩ := h.1 θ
    refine ⟨θ', ?_, h'⟩
    intro x hx
    rw [h']
    exact hθ x hx
  · intro θ' hθ'
    obtain ⟨θ, h'⟩ := h.2 θ'
    refine ⟨θ, ?_, h'⟩
    intro x hx
    rw [h']
    exact hθ' x hx

theorem words_eq_of_sameOperatorSets {G1 : Set (Fin Δ1.rank → M)} {G2 : Set (Fin Δ2.rank → M)} (h : SameOperatorSets Δ1 Δ2 G1 G2)
    (g : M) : ∀ m, Δ1.iteratedActions G1 g m = Δ2.iteratedActions G2 g m
  | 0 => rfl
  | m + 1 => by
    have ih := words_eq_of_sameOperatorSets h g m
    ext y
    simp only [DerivationDatum.iteratedActions, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨θ, hθ, z, hz, rfl⟩
      obtain ⟨θ', hθ', he⟩ := h.1 θ hθ
      exact ⟨θ', hθ', z, ih ▸ hz, (he z).symm⟩
    · rintro ⟨θ', hθ', z, hz, rfl⟩
      obtain ⟨θ, hθ, he⟩ := h.2 θ' hθ'
      exact ⟨θ, hθ, z, ih.symm ▸ hz, (he z).symm⟩

theorem coeffGens_eq_of_sameOperatorSets {G1 : Set (Fin Δ1.rank → M)} {G2 : Set (Fin Δ2.rank → M)} (h : SameOperatorSets Δ1 Δ2 G1 G2)
    (S : Set (M × ℚ)) (ι : ℚ) : Δ1.coeffGens G1 S ι = Δ2.coeffGens G2 S ι := by
  ext p
  simp only [DerivationDatum.coeffGens, Set.mem_ofPred_eq, words_eq_of_sameOperatorSets h]

theorem orderRatios_eq_of_sameOperatorSets {G1 : Set (Fin Δ1.rank → M)} {G2 : Set (Fin Δ2.rank → M)} (h : SameOperatorSets Δ1 Δ2 G1 G2)
    (S : Set (M × ℚ)) (q : Ideal M) : Δ1.orderRatios G1 S q = Δ2.orderRatios G2 S q := by
  ext ρ
  simp only [DerivationDatum.orderRatios, Set.mem_ofPred_eq, words_eq_of_sameOperatorSets h]

theorem nextInvariant_eq_of_sameOperatorSets {G1 : Set (Fin Δ1.rank → M)} {G2 : Set (Fin Δ2.rank → M)} (h : SameOperatorSets Δ1 Δ2 G1 G2)
    (S : Set (M × ℚ)) (q : Ideal M) : Δ1.nextInvariant G1 S q = Δ2.nextInvariant G2 S q := by
  unfold DerivationDatum.nextInvariant
  rw [orderRatios_eq_of_sameOperatorSets h]

variable (hs : SameOperators Δ1 Δ2) (hR : Δ1.ideal = Δ2.ideal) (q : Ideal M)
include hs hR

theorem S_eq_of_sameOperators : ∀ xs, Δ1.stageGens q xs = Δ2.stageGens q xs
  | [] => by simp only [DerivationDatum.stageGens, hR]
  | x :: xs => by
    simp only [DerivationDatum.stageGens]
    rw [S_eq_of_sameOperators xs, nextInvariant_eq_of_sameOperatorSets (sameOperatorSets_G hs xs), coeffGens_eq_of_sameOperatorSets (sameOperatorSets_G hs xs)]

theorem nextStageInvariant_eq_of_sameOperators (xs : List M) : Δ1.nextStageInvariant q xs = Δ2.nextStageInvariant q xs := by
  unfold DerivationDatum.nextStageInvariant
  rw [S_eq_of_sameOperators hs hR q xs, nextInvariant_eq_of_sameOperatorSets (sameOperatorSets_G hs xs)]

theorem Cof_eq_of_sameOperators (xs : List M) (a : WithTop ℚ) : Δ1.stageCoeffRees q xs a = Δ2.stageCoeffRees q xs a := by
  unfold DerivationDatum.stageCoeffRees
  rw [S_eq_of_sameOperators hs hR q xs, coeffGens_eq_of_sameOperatorSets (sameOperatorSets_G hs xs)]

theorem J_eq_of_sameOperators (xs : List M) : Δ1.terminalRees q xs = Δ2.terminalRees q xs := by
  unfold DerivationDatum.terminalRees
  exact Cof_eq_of_sameOperators hs hR q xs ⊤

theorem isContactSystem_iff_of_sameOperators : ∀ xs, Δ1.IsContactSystem q xs ↔ Δ2.IsContactSystem q xs
  | [] => Iff.rfl
  | x :: xs => by
    simp only [DerivationDatum.IsContactSystem]
    rw [isContactSystem_iff_of_sameOperators xs, nextStageInvariant_eq_of_sameOperators hs hR q xs, Cof_eq_of_sameOperators hs hR q xs]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨θ, hθ, hx⟩
      obtain ⟨θ', hθ', he⟩ := (sameOperatorSets_G hs xs).1 θ hθ
      exact ⟨θ', hθ', by rw [he]; exact hx⟩
    · rintro ⟨θ', hθ', hx⟩
      obtain ⟨θ, hθ, he⟩ := (sameOperatorSets_G hs xs).2 θ' hθ'
      exact ⟨θ, hθ, by rw [he]; exact hx⟩

theorem invariantList_eq_of_sameOperators : ∀ xs, Δ1.invariantList q xs = Δ2.invariantList q xs
  | [] => rfl
  | x :: xs => by
    simp only [DerivationDatum.invariantList]
    rw [invariantList_eq_of_sameOperators xs, nextStageInvariant_eq_of_sameOperators hs hR q xs]

theorem isCompleteContactSystem_iff_of_sameOperators (xs : List M) : Δ1.IsCompleteContactSystem q xs ↔ Δ2.IsCompleteContactSystem q xs := by
  unfold DerivationDatum.IsCompleteContactSystem
  rw [isContactSystem_iff_of_sameOperators hs hR q xs, nextStageInvariant_eq_of_sameOperators hs hR q xs]

end ops

section local_map
variable {T : Type*} [CommRing T] [IsLocalRing T] {M : Type*} [CommRing M]

theorem map_le_map_of_filtrationLeAt_comap_maximalIdeal (π : M →+* T) {A B : ℚ → Ideal M}
    (h : FiltrationLeAt ((IsLocalRing.maximalIdeal T).comap π) A B) (e : ℚ) : (A e).map π ≤ (B e).map π := by
  rw [Ideal.map_le_iff_le_comap]
  intro y hy
  obtain ⟨u, hu, huy⟩ := h e y hy
  have hu' : IsUnit (π u) := by
    by_contra hn
    exact hu (Ideal.mem_comap.mpr ((IsLocalRing.mem_maximalIdeal _).mpr hn))
  rw [Ideal.mem_comap]
  have h1 : π (u * y) ∈ (B e).map π := Ideal.mem_map_of_mem π huy
  rw [map_mul] at h1
  have h2 := Ideal.mul_mem_left ((B e).map π) ((hu'.unit⁻¹ : Tˣ) : T) h1
  rwa [← mul_assoc, IsUnit.val_inv_mul, one_mul] at h2

theorem map_eq_map_of_filtrationEqAt_comap_maximalIdeal (π : M →+* T) {A B : ℚ → Ideal M}
    (h : FiltrationEqAt ((IsLocalRing.maximalIdeal T).comap π) A B) (e : ℚ) : (A e).map π = (B e).map π :=
  le_antisymm (map_le_map_of_filtrationLeAt_comap_maximalIdeal π h.1 e) (map_le_map_of_filtrationLeAt_comap_maximalIdeal π h.2 e)

end local_map

section zig
variable {T : Type u} [CommRing T] [IsLocalRing T]

def HasSameZigzagInvariants (D D' : PointedDatum.{u, v} T) : Prop :=
  EquivInvariantPair (D.n, D.Δ.invariantAt D.pointIdeal) (D'.n, D'.Δ.invariantAt D'.pointIdeal) ∧
    ∀ e, (D.Δ.terminalReesAt D.pointIdeal e).map D.π = (D'.Δ.terminalReesAt D'.pointIdeal e).map D'.π

theorem hasSameZigzagInvariants_symm {D D' : PointedDatum.{u, v} T} (h : HasSameZigzagInvariants D D') : HasSameZigzagInvariants D' D :=
  ⟨equivInvariantPair_symm h.1, fun e => (h.2 e).symm⟩

theorem hasSameZigzagInvariants_trans {D D' D'' : PointedDatum.{u, v} T} (h : HasSameZigzagInvariants D D') (h' : HasSameZigzagInvariants D' D'') : HasSameZigzagInvariants D D'' :=
  ⟨equivInvariantPair_trans h.1 h'.1, fun e => (h.2 e).trans (h'.2 e)⟩

theorem R_le_q_of_ok (D : PointedDatum.{u, v} T) (hD : D.IsDatumWithIdealInKer) : D.Δ.ideal ≤ D.pointIdeal := by
  intro x hx
  have h := hD.2 hx
  rw [RingHom.mem_ker] at h
  show D.π x ∈ IsLocalRing.maximalIdeal T
  rw [h]
  exact Ideal.zero_mem _

theorem isPrime_q (D : PointedDatum.{u, v} T) : D.pointIdeal.IsPrime := by
  haveI := (IsLocalRing.maximalIdeal.isMaximal T).isPrime
  exact Ideal.IsPrime.comap _

theorem vecMul_dotProduct_inv_mulVec {R : Type*} [CommRing R] {r : ℕ} (g : Matrix (Fin r) (Fin r) R) (hg : IsUnit g.det)
    (η w : Fin r → R) : ∑ j, (∑ i, η i * g i j) * ∑ k, (g⁻¹) j k * w k = ∑ i, η i * w i := by
  have := Matrix.dotProduct_mulVec η g ((g⁻¹).mulVec w)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv g hg, Matrix.one_mulVec] at this
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec] at this
  exact this.symm

theorem vecMul_dotProduct_eq_dotProduct_mulVec {R : Type*} [CommRing R] {r : ℕ} (a : Matrix (Fin r) (Fin r) R) (η w : Fin r → R) :
    ∑ i, (∑ j, η j * a j i) * w i = ∑ j, η j * ∑ i, a j i * w i := by
  have := Matrix.dotProduct_mulVec η a w
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec] at this
  exact this.symm

theorem sum_smul_der_apply {M : Type*} [CommRing M] {r : ℕ} (a : Fin r → M) (Dd : Fin r → IntDerivation M) (x : M) :
    (∑ i, a i • Dd i) x = ∑ i, a i * Dd i x := by
  rw [show (∑ i, a i • Dd i) x = (Derivation.coeFnAddMonoidHom (∑ i, a i • Dd i)) x from rfl, map_sum,
    Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom]

theorem exists_ders_of_invertible_change_of_basis {M M' : Type v} [CommRing M] [CommRing M'] (Δ : DerivationDatum M) (Δ' : DerivationDatum M') (σ : M →+* M')
    (h : Δ'.rank = Δ.rank) (g : Matrix (Fin Δ.rank) (Fin Δ.rank) M') (hg : IsUnit g.det)
    (hact : ∀ i f, Δ'.derivation (Fin.cast h.symm i) (σ f) = ∑ j, g i j * σ (Δ.derivation j f)) (hR : Δ'.ideal = Δ.ideal.map σ) :
    ∃ D'' : Fin Δ.rank → IntDerivation M', Δ.CompatibleDerivations σ D'' ∧ SameOperators (Δ.baseChange σ D'') Δ' ∧
      (Δ.baseChange σ D'').ideal = Δ'.ideal := by
  obtain ⟨r', Dd, c', R'⟩ := Δ'
  dsimp only at h hact hR ⊢
  subst h
  simp only [Fin.cast_eq_self] at hact
  let D'' : Fin Δ.rank → IntDerivation M' := fun j => ∑ i, (g⁻¹) j i • Dd i
  have hD''v : ∀ j x, D'' j x = ∑ i, (g⁻¹) j i * Dd i x := fun j x => sum_smul_der_apply _ _ x
  refine ⟨D'', ?_, ?_, hR.symm⟩
  · intro j f
    rw [hD''v]
    simp only [hact]
    have e1 : ∑ i, (g⁻¹) j i * ∑ k, g i k * σ (Δ.derivation k f) = ∑ k, (g⁻¹ * g) j k * σ (Δ.derivation k f) := by
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    rw [e1, Matrix.nonsing_inv_mul g hg]
    simp [Matrix.one_apply]
  · constructor
    · intro η
      refine ⟨fun i => ∑ j, η j * (g⁻¹) j i, fun f => ?_⟩
      show ∑ i : Fin Δ.rank, (∑ j : Fin Δ.rank, η j * (g⁻¹) j i) * Dd i f = ∑ j : Fin Δ.rank, η j * D'' j f
      refine (vecMul_dotProduct_eq_dotProduct_mulVec (g⁻¹) η (fun i => Dd i f)).trans ?_
      exact Finset.sum_congr rfl fun j _ => by rw [hD''v]
    · intro η
      refine ⟨fun j => ∑ i, η i * g i j, fun f => ?_⟩
      show ∑ j : Fin Δ.rank, (∑ i : Fin Δ.rank, η i * g i j) * D'' j f = ∑ i : Fin Δ.rank, η i * Dd i f
      refine Eq.trans ?_ (vecMul_dotProduct_inv_mulVec g hg η (fun i => Dd i f))
      exact Finset.sum_congr rfl fun j _ => by rw [hD''v]

theorem hasSameZigzagInvariants_of_isBaseChangeMove (D D' : PointedDatum.{u, v} T) (hD : D.IsDatumWithIdealInKer) (hD' : D'.IsDatumWithIdealInKer) (hm : IsBaseChangeMove D D') :
    HasSameZigzagInvariants D D' := by
  obtain ⟨σ, h, g, hg, hact, hR, hπ, hn⟩ := hm
  obtain ⟨D'', hcomp, hso, hRe⟩ := exists_ders_of_invertible_change_of_basis D.Δ D'.Δ σ h g hg hact hR
  have hDd : D.Δ.IsLieDatum := hD.1
  have hD'd : D'.Δ.IsLieDatum := hD'.1
  have hq : D.pointIdeal.IsPrime := isPrime_q D
  have hq' : D'.pointIdeal.IsPrime := isPrime_q D'
  have hqq : D'.pointIdeal.comap σ = D.pointIdeal := by
    show ((IsLocalRing.maximalIdeal T).comap D'.π).comap σ = (IsLocalRing.maximalIdeal T).comap D.π
    rw [Ideal.comap_comap, hπ]
  have hRq : D.Δ.ideal ≤ D.pointIdeal := R_le_q_of_ok D hD
  have hR'q : D'.Δ.ideal ≤ D'.pointIdeal := R_le_q_of_ok D' hD'
  obtain ⟨xs0, hrun0, -⟩ := (AnyUniverse.contactsLeRankAndRunExists D.Δ D.pointIdeal hDd hq hRq).2
  have hb := StageComparison.isCompleteContactSystem_baseChange D.Δ σ D'' hDd hcomp D.pointIdeal hRq D'.pointIdeal hqq xs0 hrun0
  have hrun' : D'.Δ.IsCompleteContactSystem D'.pointIdeal (xs0.map σ) := (isCompleteContactSystem_iff_of_sameOperators hso hRe D'.pointIdeal _).mp hb.1
  have h2' := (AnyUniverse.invariantIndependentOfContacts D'.Δ D'.pointIdeal hD'd hq' hR'q).2 _ hrun'
  have h2 := (AnyUniverse.invariantIndependentOfContacts D.Δ D.pointIdeal hDd hq hRq).2 xs0 hrun0
  refine ⟨?_, fun e => ?_⟩
  · rw [h2'.1, ← invariantList_eq_of_sameOperators hso hRe D'.pointIdeal (xs0.map σ), hb.2.1, ← h2.1, hn]
    exact equivInvariantPair_refl _
  · have e1 := map_eq_map_of_filtrationEqAt_comap_maximalIdeal D.π h2.2 e
    have e2 := map_eq_map_of_filtrationEqAt_comap_maximalIdeal D'.π h2'.2 e
    have e3 := map_eq_map_of_filtrationEqAt_comap_maximalIdeal D'.π hb.2.2 e
    rw [J_eq_of_sameOperators hso hRe D'.pointIdeal (xs0.map σ)] at e3
    rw [e1, e2, e3]
    simp only [Ideal.map_map, hπ]

theorem hasSameZigzagInvariants_of_isRestrictionMove (D D' : PointedDatum.{u, v} T) (hD : D.IsDatumWithIdealInKer) (hD' : D'.IsDatumWithIdealInKer) (hm : IsRestrictionMove D D') :
    HasSameZigzagInvariants D D' := by
  obtain ⟨x, Y, p, ρ, hres, hπ, hn⟩ := hm
  have hq : D.pointIdeal.IsPrime := isPrime_q D
  have hRq := R_le_q_of_ok D hD
  have h4 := AnyUniverse.invariantEqOneConsOfRestriction D.Δ x Y D'.Δ p ρ D.pointIdeal hD.1 hD'.1 hres hq hRq
  have hqm : D.pointIdeal.map p = D'.pointIdeal := by
    have e : D.pointIdeal = D'.pointIdeal.comap p := by
      show (IsLocalRing.maximalIdeal T).comap D.π = ((IsLocalRing.maximalIdeal T).comap D'.π).comap p
      rw [Ideal.comap_comap, hπ]
    rw [e, Ideal.map_comap_of_surjective p hres.2.2.1]
  rw [hqm] at h4
  refine ⟨?_, fun e => ?_⟩
  · rw [h4.2.2.2.1, ← hn]
    exact equivInvariantPair_succ_one_cons _ _
  · have e1 := map_eq_map_of_filtrationEqAt_comap_maximalIdeal D'.π h4.2.2.2.2 e
    rw [e1, Ideal.map_map, hπ]

theorem ok_of_zigzag {D D' : PointedDatum.{u, v} T} (hz : MoveZigzag D D') : D.IsDatumWithIdealInKer := by
  cases hz with
  | refl _ h => exact h
  | head h _ _ => exact h

theorem hasSameZigzagInvariants_of_zigzag {D D' : PointedDatum.{u, v} T} (hz : MoveZigzag D D') : HasSameZigzagInvariants D D' := by
  induction hz with
  | refl D _ => exact ⟨equivInvariantPair_refl _, fun e => rfl⟩
  | @head D1 D2 D3 hD hm hz ih =>
    have hD' := ok_of_zigzag hz
    have h1 : HasSameZigzagInvariants D1 D2 := by
      rcases hm with h | h | h | h
      · exact hasSameZigzagInvariants_of_isBaseChangeMove _ _ hD hD' h
      · exact hasSameZigzagInvariants_symm (hasSameZigzagInvariants_of_isBaseChangeMove _ _ hD' hD h)
      · exact hasSameZigzagInvariants_of_isRestrictionMove _ _ hD hD' h
      · exact hasSameZigzagInvariants_symm (hasSameZigzagInvariants_of_isRestrictionMove _ _ hD' hD h)
    exact hasSameZigzagInvariants_trans h1 ih

end zig

theorem zigzagPreservesInvariants : ZigzagPreservesInvariants.{u, v} := by
  intro T _ _ D D' hz
  exact hasSameZigzagInvariants_of_zigzag hz

end Foliation.AllRanks.Global.Stages

end
