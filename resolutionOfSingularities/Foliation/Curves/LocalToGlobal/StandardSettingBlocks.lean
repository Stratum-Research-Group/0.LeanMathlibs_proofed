import Foliation.Curves.LocalToGlobal.StrictHenselianSetting
import Foliation.Curves.LocalToGlobal.BlockBasisMatrix
import Foliation.Curves.LocalToGlobal.ResidueDerivationVanishing

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing Local.Derivations LocalToGlobal

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [Field E] [Algebra k E]

section Res

variable (S : StrictHenselianSetting k Ω E) [IsLocalRing S.kummerNormalization]

noncomputable def evOnResidueField (c : ResidueField S.kummerNormalization) : Ω :=
  S.residueEval ((Function.surjInv residue_surjective c : S.kummerNormalization) : E)

variable {S}

theorem ev_zero_of_add (hev_add : ∀ a ∈ S.kummerNormalization, ∀ b ∈ S.kummerNormalization, S.residueEval (a + b) = S.residueEval a + S.residueEval b) :
    S.residueEval 0 = 0 := by
  have := hev_add 0 (zero_mem _) 0 (zero_mem _)
  rw [add_zero] at this
  exact left_eq_add.mp this

theorem ev_neg_of_add (hev_add : ∀ a ∈ S.kummerNormalization, ∀ b ∈ S.kummerNormalization, S.residueEval (a + b) = S.residueEval a + S.residueEval b)
    {a : E} (ha : a ∈ S.kummerNormalization) : S.residueEval (-a) = -S.residueEval a := by
  have := hev_add a ha (-a) (neg_mem ha)
  rw [add_neg_cancel, ev_zero_of_add hev_add] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem evOnResidueField_residue (hres : ∀ x : S.kummerNormalization, x ∈ maximalIdeal S.kummerNormalization ↔ S.residueEval x = 0)
    (hev_add : ∀ a ∈ S.kummerNormalization, ∀ b ∈ S.kummerNormalization, S.residueEval (a + b) = S.residueEval a + S.residueEval b) (x : S.kummerNormalization) :
    evOnResidueField S (residue S.kummerNormalization x) = S.residueEval x := by
  set x' : S.kummerNormalization := Function.surjInv residue_surjective (residue S.kummerNormalization x)
  have h1 : residue S.kummerNormalization x' = residue S.kummerNormalization x := Function.surjInv_eq residue_surjective _
  have h2 : x' - x ∈ maximalIdeal S.kummerNormalization := by
    rw [← residue_eq_zero_iff, map_sub, h1, sub_self]
  rw [hres] at h2
  have h3 := hev_add (x : E) x.2 ((x' - x : S.kummerNormalization) : E) (x' - x).2
  rw [h2, add_zero] at h3
  show S.residueEval (x' : E) = S.residueEval x
  rw [← h3]; congr 1; simp

theorem evOnResidueField_eq_zero_iff (hres : ∀ x : S.kummerNormalization, x ∈ maximalIdeal S.kummerNormalization ↔ S.residueEval x = 0)
    (hev_add : ∀ a ∈ S.kummerNormalization, ∀ b ∈ S.kummerNormalization, S.residueEval (a + b) = S.residueEval a + S.residueEval b) (c : ResidueField S.kummerNormalization) :
    evOnResidueField S c = 0 ↔ c = 0 := by
  obtain ⟨x, rfl⟩ := residue_surjective c
  rw [evOnResidueField_residue hres hev_add, ← hres, residue_eq_zero_iff]

end Res

def kummerRootsOsharp (S : StrictHenselianSetting k Ω E) (hr : S.numRoots ≤ S.dim) (hnmem : ∀ l, S.regularParams l ∈ S.kummerNormalization) (i : Fin S.numRoots) : S.kummerNormalization :=
  ⟨S.regularParams (Fin.castLE hr i), hnmem _⟩

section Count

variable (S : StrictHenselianSetting k Ω E) {t : ℕ} {q : Fin t → ℕ} (σ : {l : Fin S.dim // S.numRoots ≤ (l : ℕ)} ≃ Σ j, Fin (q j))

theorem blockLength_eq_of_blk (hblk : ∀ (l : Fin S.dim) (hl : S.numRoots ≤ (l : ℕ)), S.block l = (σ ⟨l, hl⟩).1) (l : Fin S.dim)
    (hl : S.numRoots ≤ (l : ℕ)) : S.blockLength l = q (σ ⟨l, hl⟩).1 := by
  classical
  set j := (σ ⟨l, hl⟩).1
  unfold StrictHenselianSetting.blockLength
  rw [Finset.card_filter]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l' : Fin S.dim => S.numRoots ≤ (l' : ℕ))]
  have h2 : ∑ l' : {l' : Fin S.dim // ¬ S.numRoots ≤ (l' : ℕ)},
      (if S.numRoots ≤ ((l' : Fin S.dim) : ℕ) ∧ S.block l' = S.block l then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun l' _ => by rw [if_neg (fun h => l'.2 h.1)]
  rw [h2, add_zero]
  have h3 : ∀ x : {l' : Fin S.dim // S.numRoots ≤ (l' : ℕ)},
      (if S.numRoots ≤ ((x : Fin S.dim) : ℕ) ∧ S.block x = S.block l then 1 else 0) =
        (if (σ x).1 = j then 1 else 0) := by
    intro x
    have hx : S.block x = S.block l ↔ (σ x).1 = j := by
      rw [hblk x x.2, hblk l hl]
      exact ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
    simp only [x.2, true_and, hx]
  rw [Finset.sum_congr rfl fun x _ => h3 x]
  rw [Fintype.sum_equiv σ (fun x => if (σ x).1 = j then 1 else 0) (fun p => if p.1 = j then 1 else 0)
    (fun _ => rfl)]
  rw [Fintype.sum_sigma]
  simp [apply_ite Finset.card]

theorem isStandard_blocks_of_sigmaEquiv (hpos : ∀ (l : Fin S.dim) (hl : S.numRoots ≤ (l : ℕ)), S.blockPosition l = (σ ⟨l, hl⟩).2)
    (hblk : ∀ (l : Fin S.dim) (hl : S.numRoots ≤ (l : ℕ)), S.block l = (σ ⟨l, hl⟩).1) :
    ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.blockPosition l < S.blockLength l ∧
      ∀ l' : Fin S.dim, S.numRoots ≤ (l' : ℕ) → S.block l = S.block l' → S.blockPosition l = S.blockPosition l' → l = l' := by
  intro l hl
  refine ⟨by rw [hpos l hl, blockLength_eq_of_blk S σ hblk l hl]; exact (σ ⟨l, hl⟩).2.2, fun l' hl' hb hp => ?_⟩
  rw [hblk l hl, hblk l' hl'] at hb
  rw [hpos l hl, hpos l' hl'] at hp
  have h1 : (σ ⟨l, hl⟩).1 = (σ ⟨l', hl'⟩).1 := Fin.ext hb
  have h2 : σ ⟨l, hl⟩ = σ ⟨l', hl'⟩ :=
    Sigma.ext h1 ((Fin.heq_ext_iff (congrArg q h1)).mpr hp)
  exact congrArg Subtype.val (σ.injective h2)

end Count

section Link

variable {S : StrictHenselianSetting k Ω E} [IsLocalRing S.kummerNormalization]

theorem sum_ite_lt_eq_sum_castLE {M : Type*} [AddCommMonoid M] {e r : ℕ} (hr : r ≤ e) (F : Fin e → M) :
    (∑ i : Fin e, if (i : ℕ) < r then F i else 0) = ∑ i : Fin r, F (Fin.castLE hr i) := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i : Fin e => (i : ℕ) < r)]
  have h2 : ∑ i : {i : Fin e // ¬ (i : ℕ) < r}, (if ((i : Fin e) : ℕ) < r then F i else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [if_neg i.2]
  rw [h2, add_zero]
  let eqv : Fin r ≃ {i : Fin e // (i : ℕ) < r} :=
    { toFun := fun i => ⟨Fin.castLE hr i, i.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun i => Fin.ext rfl
      right_inv := fun x => Subtype.ext (Fin.ext rfl) }
  rw [← Fintype.sum_equiv eqv (fun i => F (Fin.castLE hr i)) _ (fun i => by simp [eqv, i.2])]

theorem sum_ge_eq_sum_sigma {M : Type*} [AddCommMonoid M] {e r : ℕ} {t : ℕ} {q : Fin t → ℕ}
    (σ : {l : Fin e // r ≤ (l : ℕ)} ≃ Σ j, Fin (q j)) (F : Fin e → M) (G : (Σ j, Fin (q j)) → M)
    (hFG : ∀ (l : Fin e) (hl : r ≤ (l : ℕ)), F l = G (σ ⟨l, hl⟩)) :
    (∑ l : Fin e, if r ≤ (l : ℕ) then F l else 0) = ∑ p, G p := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l : Fin e => r ≤ (l : ℕ))]
  have h2 : ∑ l : {l : Fin e // ¬ r ≤ (l : ℕ)}, (if r ≤ ((l : Fin e) : ℕ) then F l else 0) = 0 :=
    Finset.sum_eq_zero fun l _ => by rw [if_neg l.2]
  rw [h2, add_zero]
  rw [Fintype.sum_equiv σ _ G (fun x => by rw [if_pos x.2, hFG x x.2])]

theorem nablaLink_of_normalizedDerivation (D : Derivation k E E) (hD : S.normalizedDerivation = D)
    (hδ : ∀ x ∈ S.kummerNormalization, D x ∈ S.kummerNormalization)
    (hδm : ∀ x ∈ maximalIdeal S.kummerNormalization, restrictDerivationToSubalgebra S.kummerNormalization D hδ x ∈ maximalIdeal S.kummerNormalization)
    (hres : ∀ x : S.kummerNormalization, x ∈ maximalIdeal S.kummerNormalization ↔ S.residueEval x = 0)
    (hev_add : ∀ a ∈ S.kummerNormalization, ∀ b ∈ S.kummerNormalization, S.residueEval (a + b) = S.residueEval a + S.residueEval b)
    (hev_one : S.residueEval 1 = 1)
    (hr : S.numRoots ≤ S.dim) (N : Fin S.dim → S.kummerNormalization) (hN_eq : ∀ l, (N l : E) = S.regularParams l)
    (hspan : Ideal.span (Set.range N) = maximalIdeal S.kummerNormalization)
    (u : Fin S.numRoots → S.kummerNormalization) (hu_eq : ∀ i, (u i : E) = S.regularParams (Fin.castLE hr i))
    (hu : ∀ i, u i ∈ maximalIdeal S.kummerNormalization)
    (hlog : ∀ i, ∃ a, restrictDerivationToSubalgebra S.kummerNormalization D hδ (u i) = a * u i)
    {t : ℕ} (v : Fin t → CotangentQuotient u hu) (q : Fin t → ℕ)
    (α : ∀ j, Fin (q j) → ResidueField S.kummerNormalization)
    (hrel : ∀ j, (⇑(cotangentQuotientConnection (restrictDerivationToSubalgebra S.kummerNormalization D hδ) hδm u hu hlog))^[q j] (v j) =
      -∑ i, α j i • (⇑(cotangentQuotientConnection (restrictDerivationToSubalgebra S.kummerNormalization D hδ) hδm u hu hlog))^[i] (v j))
    (y : (Σ j, Fin (q j)) → maximalIdeal S.kummerNormalization)
    (hy : ∀ p, toCotangentQuotient u hu (y p) =
      (⇑(cotangentQuotientConnection (restrictDerivationToSubalgebra S.kummerNormalization D hδ) hδm u hu hlog))^[p.2] (v p.1))
    (σ : {l : Fin S.dim // S.numRoots ≤ (l : ℕ)} ≃ Σ j, Fin (q j))
    (hn : ∀ (l : Fin S.dim) (hl : S.numRoots ≤ (l : ℕ)), S.regularParams l = ((y (σ ⟨l, hl⟩) : S.kummerNormalization) : E))
    (hpos : ∀ (l : Fin S.dim) (hl : S.numRoots ≤ (l : ℕ)), S.blockPosition l = (σ ⟨l, hl⟩).2)
    (hblk : ∀ (l : Fin S.dim) (hl : S.numRoots ≤ (l : ℕ)), S.block l = (σ ⟨l, hl⟩).1)
    (halpha : ∀ (l : Fin S.dim) (hl : S.numRoots ≤ (l : ℕ)), S.connectionCoeff l = evOnResidueField S (α (σ ⟨l, hl⟩).1 (σ ⟨l, hl⟩).2)) :
    ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → ∃ b : Fin S.dim → E,
      (∀ l', b l' ∈ S.kummerNormalization ∧ S.residueEval (b l') = S.connectionMatrix l l') ∧
      ∃ (g : Fin S.dim → E) (h : Fin S.dim → Fin S.dim → E), (∀ i, g i ∈ S.kummerNormalization) ∧ (∀ i j, h i j ∈ S.kummerNormalization) ∧
        S.derivParam l = (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then b l' * S.regularParams l' else 0) +
          (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then S.regularParams i * g i else 0) + ∑ i, ∑ j, S.regularParams i * S.regularParams j * h i j := by
  classical
  intro l hl
  obtain ⟨b', hb', hmem⟩ := nabla_matrix_eq_companionBlockMatrix (restrictDerivationToSubalgebra S.kummerNormalization D hδ) hδm u hu hlog v q α
    hrel y hy (σ ⟨l, hl⟩)
  obtain ⟨g0, h0, hgh⟩ := exists_sum_of_mem_sq_sup_span N hspan u hmem
  have hevR1 : evOnResidueField S 1 = 1 := by
    rw [← map_one (residue S.kummerNormalization), evOnResidueField_residue hres hev_add]; exact hev_one
  have hevR0 : evOnResidueField S 0 = 0 := by
    rw [← map_zero (residue S.kummerNormalization), evOnResidueField_residue hres hev_add]; exact ev_zero_of_add hev_add
  have hevRneg : ∀ c, evOnResidueField S (-c) = -evOnResidueField S c := by
    intro c
    obtain ⟨x, rfl⟩ := residue_surjective c
    rw [← map_neg, evOnResidueField_residue hres hev_add, evOnResidueField_residue hres hev_add]
    exact ev_neg_of_add hev_add x.2
  refine ⟨fun l' => if h : S.numRoots ≤ (l' : ℕ) then ((b' (σ ⟨l', h⟩) : S.kummerNormalization) : E) else 0, fun l' => ?_,
    fun i => if h : (i : ℕ) < S.numRoots then ((g0 ⟨i, h⟩ : S.kummerNormalization) : E) else 0,
    fun i j => ((h0 i j : S.kummerNormalization) : E), fun i => ?_, fun i j => (h0 i j).2, ?_⟩
  · by_cases h : S.numRoots ≤ (l' : ℕ)
    · simp only [dif_pos h]
      refine ⟨(b' _).2, ?_⟩
      rw [← evOnResidueField_residue hres hev_add, hb']
      have hq := blockLength_eq_of_blk S σ hblk l hl
      have hbeq : S.block l = S.block l' ↔ (σ ⟨l, hl⟩).1 = (σ ⟨l', h⟩).1 := by
        rw [hblk l hl, hblk l' h]; exact ⟨fun e => Fin.ext e, fun e => by rw [e]⟩
      unfold StrictHenselianSetting.connectionMatrix companionBlockMatrix
      simp only [hl, h, true_and, hbeq, hq, hpos l hl, hpos l' h, halpha l' h]
      split_ifs <;> simp [hevR1, hevR0, hevRneg]
    · simp only [dif_neg h]
      refine ⟨zero_mem _, ?_⟩
      rw [ev_zero_of_add hev_add]
      unfold StrictHenselianSetting.connectionMatrix
      rw [if_neg (fun hh => h hh.2.1)]
  · by_cases h : (i : ℕ) < S.numRoots
    · simp only [dif_pos h]; exact (g0 _).2
    · simp only [dif_neg h]; exact zero_mem _
  · have e1 : S.derivParam l = ((restrictDerivationToSubalgebra S.kummerNormalization D hδ (y (σ ⟨l, hl⟩)) : S.kummerNormalization) : E) := by
      rw [restrictDerivationToSubalgebra_apply, StrictHenselianSetting.derivParam, hD, hn l hl]
    have e2 := congrArg (fun z : S.kummerNormalization => (z : E)) hgh
    simp only [Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum,
      hN_eq] at e2
    rw [e1]
    rw [sum_ge_eq_sum_sigma σ (fun l' => (if h : S.numRoots ≤ (l' : ℕ) then ((b' (σ ⟨l', h⟩) : S.kummerNormalization) : E) else 0) * S.regularParams l')
      (fun p => ((b' p : S.kummerNormalization) : E) * ((y p : S.kummerNormalization) : E))
      (fun l' hl' => by simp only [dif_pos hl', hn l' hl'])]
    rw [sum_ite_lt_eq_sum_castLE hr (fun i => S.regularParams i * (if h : (i : ℕ) < S.numRoots then ((g0 ⟨i, h⟩ : S.kummerNormalization) : E) else 0))]
    have e3 : ∀ i : Fin S.numRoots, S.regularParams (Fin.castLE hr i) *
        (if h : ((Fin.castLE hr i : Fin S.dim) : ℕ) < S.numRoots then ((g0 ⟨_, h⟩ : S.kummerNormalization) : E) else 0) =
        ((u i : S.kummerNormalization) : E) * ((g0 i : S.kummerNormalization) : E) := by
      intro i
      rw [dif_pos (show ((Fin.castLE hr i : Fin S.dim) : ℕ) < S.numRoots from i.2), hu_eq]; rfl
    simp only [e3]
    linear_combination e2

end Link

section SStar

variable {S : StrictHenselianSetting k Ω E} [IsLocalRing S.kummerNormalization]

theorem nu_ne_top_of_ne_zero {a : Ω} (h : a ≠ 0) : addVal a ≠ ⊤ := by
  simp [addVal, h]

theorem sStarB0_of_coeff_ne_zero (hres : ∀ x : S.kummerNormalization, x ∈ maximalIdeal S.kummerNormalization ↔ S.residueEval x = 0)
    (hev_add : ∀ a ∈ S.kummerNormalization, ∀ b ∈ S.kummerNormalization, S.residueEval (a + b) = S.residueEval a + S.residueEval b)
    (hr : S.numRoots ≤ S.dim) (hn0 : ∀ i : Fin S.numRoots, S.regularParams (Fin.castLE hr i) ≠ 0) (a : Fin S.numRoots → S.kummerNormalization)
    (hlogA : ∀ i, S.normalizedDerivation (S.regularParams (Fin.castLE hr i)) = (a i : E) * S.regularParams (Fin.castLE hr i))
    {t : ℕ} (q : Fin t → ℕ) (α : ∀ j, Fin (q j) → ResidueField S.kummerNormalization)
    (σ : {l : Fin S.dim // S.numRoots ≤ (l : ℕ)} ≃ Σ j, Fin (q j))
    (halpha : ∀ (l : Fin S.dim) (hl : S.numRoots ≤ (l : ℕ)), S.connectionCoeff l = evOnResidueField S (α (σ ⟨l, hl⟩).1 (σ ⟨l, hl⟩).2))
    (hB0 : (∃ i, residue S.kummerNormalization (a i) ≠ 0) ∨ ∃ j i, α j i ≠ 0) : S.minSlope ≠ ⊤ := by
  classical
  unfold StrictHenselianSetting.minSlope
  rcases hB0 with ⟨i, hi⟩ | ⟨j, i, hji⟩
  · have habar : S.derivParamLogResidue (Fin.castLE hr i) = S.residueEval (a i) := by
      unfold StrictHenselianSetting.derivParamLogResidue StrictHenselianSetting.derivParamLogCoeff
      rw [hlogA, mul_div_cancel_right₀ _ (hn0 _)]
    have hne : S.derivParamLogResidue (Fin.castLE hr i) ≠ 0 := by
      rw [habar, ← evOnResidueField_residue hres hev_add]
      exact fun h => hi ((evOnResidueField_eq_zero_iff hres hev_add _).mp h)
    refine ne_top_of_le_ne_top ?_ ((min_le_right _ _).trans (iInf_le _ (Fin.castLE hr i)))
    rw [if_pos ⟨i.2, hne⟩]
    exact nu_ne_top_of_ne_zero hne
  · set x := σ.symm ⟨j, i⟩ with hx
    have hσx : σ x = ⟨j, i⟩ := by rw [hx, Equiv.apply_symm_apply]
    have hal : S.connectionCoeff x.1 ≠ 0 := by
      rw [halpha x.1 x.2]
      have : (⟨x.1, x.2⟩ : {l : Fin S.dim // S.numRoots ≤ (l : ℕ)}) = x := rfl
      rw [this, hσx]
      exact fun h => hji ((evOnResidueField_eq_zero_iff hres hev_add _).mp h)
    have h2 : S.connectionSlope ≤ (if S.numRoots ≤ ((x.1 : Fin S.dim) : ℕ) ∧ S.connectionCoeff x.1 ≠ 0 then
        ((addValReal (S.connectionCoeff x.1) / ((S.blockLength x.1 : ℝ) - S.blockPosition x.1) : ℝ) : EReal) else ⊤) := by
      unfold StrictHenselianSetting.connectionSlope; exact iInf_le (fun l : Fin S.dim => _) x.1
    refine ne_top_of_le_ne_top ?_ ((min_le_left _ _).trans h2)
    rw [if_pos ⟨x.2, hal⟩]
    exact EReal.coe_ne_top _

end SStar

end Foliation.Curves.LocalToGlobal
