import Foliation.AllRanks.Local.LieAlgebroid.ResidueAlgebroidStatements
import Foliation.AllRanks.Local.LieAlgebroid.SharpResidue
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure
import Foliation.Curves.Local.Derivations.LocalTheoryComplete
import Foliation.AllRanks.Local.TerminalCase.AnchorPreservesResidueField

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid
open IsLocalRing

theorem coefficients_mem_maximalIdeal_of_sum_mem_sq {R : Type*} [CommRing R] [IsRegularLocalRing R] {ι : Type*} [Fintype ι]
    (f : ι → R) (hspan : Ideal.span (Set.range f) = maximalIdeal R)
    (hdim : (((Fintype.card ι : ℕ) : ℕ∞) : WithBot ℕ∞) = ringKrullDim R)
    (c : ι → R) (hc : ∑ i, c i * f i ∈ maximalIdeal R ^ 2) : ∀ i, c i ∈ maximalIdeal R := by
  have hf : ∀ i, f i ∈ maximalIdeal R := fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  let g : ι → maximalIdeal R := fun i => ⟨f i, hf i⟩
  let v : ι → CotangentSpace R := fun i => (maximalIdeal R).toCotangent (g i)
  have hsp : Submodule.span (ResidueField R) (Set.range v) = ⊤ := by
    have e : Set.range v = (maximalIdeal R).toCotangent '' Set.range g := by
      rw [← Set.range_comp]; rfl
    rw [e, CotangentSpace.span_image_eq_top_iff]
    apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact hspan
  have hfr : Fintype.card ι = Module.finrank (ResidueField R) (CotangentSpace R) := by
    have h1 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, ← hdim] at h1
    exact_mod_cast h1.symm
  have hli : LinearIndependent (ResidueField R) v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hsp.ge hfr
  have hsum : ∑ i, residue R (c i) • v i = 0 := by
    have h0 : (maximalIdeal R).toCotangent (∑ i, c i • g i) = 0 := by
      rw [Ideal.toCotangent_eq_zero]
      simpa [g] using hc
    rw [map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← ResidueField.algebraMap_eq, algebraMap_smul]
  intro i
  have := Fintype.linearIndependent_iff.1 hli _ hsum i
  exact (residue_eq_zero_iff _).1 this

end Foliation.AllRanks.Local.LieAlgebroid

namespace Foliation.AllRanks.Local.LieAlgebroid
open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing LieAlgebroid

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

theorem nonunitSpan_eq_maximalIdeal [IsLocalRing D.boundaryNormalization] : nonunitSpan D = maximalIdeal D.boundaryNormalization := by
  apply le_antisymm
  · refine Ideal.span_le.2 fun a ha => ?_
    exact (IsLocalRing.mem_maximalIdeal a).2 ha
  · intro a ha
    exact Ideal.subset_span ((IsLocalRing.mem_maximalIdeal a).1 ha)

theorem memMaxSqAddBoundary_add {z z' : E} (h : MemMaxSqAddBoundary D z) (h' : MemMaxSqAddBoundary D z') : MemMaxSqAddBoundary D (z + z') := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨w', hw', rfl⟩ := h'
  exact ⟨w + w', add_mem hw hw', by simp⟩

theorem memMaxSqAddBoundary_zero : MemMaxSqAddBoundary D 0 := ⟨0, zero_mem _, by simp⟩

theorem memMaxSqAddBoundary_neg {z : E} (h : MemMaxSqAddBoundary D z) : MemMaxSqAddBoundary D (-z) := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨-w, neg_mem hw, by simp⟩

theorem memMaxSqAddBoundary_sub {z z' : E} (h : MemMaxSqAddBoundary D z) (h' : MemMaxSqAddBoundary D z') : MemMaxSqAddBoundary D (z - z') := by
  rw [sub_eq_add_neg]; exact memMaxSqAddBoundary_add h (memMaxSqAddBoundary_neg h')

theorem memMaxSqAddBoundary_mul_left {c z : E} (hc : c ∈ D.boundaryNormalization) (h : MemMaxSqAddBoundary D z) : MemMaxSqAddBoundary D (c * z) := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨(⟨c, hc⟩ : D.boundaryNormalization) * w, Ideal.mul_mem_left _ _ hw, by simp⟩

theorem memMaxSqAddBoundary_sum {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, MemMaxSqAddBoundary D (f i)) :
    MemMaxSqAddBoundary D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (memMaxSqAddBoundary_zero (D := D))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact memMaxSqAddBoundary_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem memMaxSqAddBoundary_mul_of_isInMaximalIdeal [IsLocalRing D.boundaryNormalization] {x y : E} (hx : IsInMaximalIdeal D.boundaryNormalization x) (hy : IsInMaximalIdeal D.boundaryNormalization y) :
    MemMaxSqAddBoundary D (x * y) := by
  refine ⟨(⟨x, hx.1⟩ : D.boundaryNormalization) * ⟨y, hy.1⟩, ?_, rfl⟩
  apply Ideal.mem_sup_left
  rw [pow_two, nonunitSpan_eq_maximalIdeal]
  exact Ideal.mul_mem_mul ((isInMaximalIdeal_iff hx.1).1 hx) ((isInMaximalIdeal_iff hy.1).1 hy)

theorem memMaxSqAddBoundary_boundary_mul {c : E} (hc : c ∈ D.boundaryNormalization) {i : Fin D.numBoundary} (hn : D.n i ∈ D.boundaryNormalization) : MemMaxSqAddBoundary D (D.n i * c) := by
  refine ⟨(⟨D.n i, hn⟩ : D.boundaryNormalization) * ⟨c, hc⟩, ?_, rfl⟩
  apply Ideal.mem_sup_right
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (show ((⟨D.n i, hn⟩ : D.boundaryNormalization) : E) ∈ Set.range D.n from ⟨i, rfl⟩))

theorem memMaxSqAddBoundary_derivation [IsLocalRing D.boundaryNormalization] {X : Derivation k E E} (hX : IsFoliationLogDerivation D X) (hT : PreservesMaxIdeal D X)
    (hn : ∀ i, D.n i ∈ D.boundaryNormalization) {z : E} (hz : MemMaxSqAddBoundary D z) : MemMaxSqAddBoundary D (X z) := by
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨y, hy, t, ht, rfl⟩ := Submodule.mem_sup.1 hw
  rw [Subalgebra.coe_add, map_add]
  refine memMaxSqAddBoundary_add ?_ ?_
  · rw [pow_two] at hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro a ha b hb
      rw [nonunitSpan_eq_maximalIdeal] at ha hb
      have ha' := (isInMaximalIdeal_iff a.2).2 ha
      have hb' := (isInMaximalIdeal_iff b.2).2 hb
      rw [Subalgebra.coe_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact memMaxSqAddBoundary_add (memMaxSqAddBoundary_mul_of_isInMaximalIdeal ha' (hT _ hb')) (memMaxSqAddBoundary_mul_of_isInMaximalIdeal hb' (hT _ ha'))
    · intro a b ha hb
      rw [Subalgebra.coe_add, map_add]; exact memMaxSqAddBoundary_add ha hb
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ ht
    · rintro a ⟨i, hi⟩
      obtain ⟨w, hw, he⟩ := hX.2.2 i
      rw [← hi, he]
      exact memMaxSqAddBoundary_boundary_mul hw (hn i)
    · simpa using (memMaxSqAddBoundary_zero (D := D))
    · intro a b _ _ ha hb
      rw [Subalgebra.coe_add, map_add]; exact memMaxSqAddBoundary_add ha hb
    · intro c a ha iha
      rw [smul_eq_mul, Subalgebra.coe_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine memMaxSqAddBoundary_add (memMaxSqAddBoundary_mul_left c.2 iha) ?_
      rw [mul_comm]
      exact memMaxSqAddBoundary_mul_left (hX.2.1 _ c.2) ⟨a, Ideal.mem_sup_right ha, rfl⟩

end Foliation.AllRanks.Local.LieAlgebroid

namespace Foliation.AllRanks.Local.LieAlgebroid
open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing LieAlgebroid

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

theorem exists_secondConnection_coefficients {e' : ℕ} {nl : Fin e' → E} {bl : Fin e' → Fin D.numBoundary → ℤ} (hc : IsHomogeneousParameterCompletion D nl bl)
    {X : Derivation k E E} (hT : PreservesMaxIdeal D X) (l : Fin e') :
    ∃ b : Fin e' → E, (∀ l', b l' ∈ D.boundaryNormalization) ∧ MemMaxSqAddBoundary D (X (nl l) - ∑ l', b l' * nl l') := by
  obtain ⟨hreg, nb, lb, hnb, hlb, hspan, -⟩ := hc.isRegularSystem
  haveI := hreg
  have hm : IsInMaximalIdeal D.boundaryNormalization (X (nl l)) := hT _ (hc.mem_maxIdeal l)
  have hmem := (isInMaximalIdeal_iff hm.1).1 hm
  rw [← hspan, ← Set.Sum.elim_range] at hmem
  obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hmem
  refine ⟨fun l' => (c (Sum.inr l') : E), fun l' => (c _).2, ?_⟩
  have he := congrArg Subtype.val hc'
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_eq_mul] at he
  push_cast at he
  have e2 : X (nl l) - ∑ l', (c (Sum.inr l') : E) * nl l' = ∑ i, D.n i * (c (Sum.inl i) : E) := by
    simp only [hlb] at he
    rw [← he, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun i _ => by rw [hnb, mul_comm]
  rw [e2]
  exact memMaxSqAddBoundary_sum _ _ fun i _ => memMaxSqAddBoundary_boundary_mul (c _).2 (by rw [← hnb i]; exact (nb i).2)

theorem secondConnection_coefficients_isInMaximalIdeal {e' : ℕ} {nl : Fin e' → E} {bl : Fin e' → Fin D.numBoundary → ℤ} (hc : IsHomogeneousParameterCompletion D nl bl)
    (b : Fin e' → E) (hb : ∀ l, b l ∈ D.boundaryNormalization) (h : MemMaxSqAddBoundary D (∑ l, b l * nl l)) :
    ∀ l, IsInMaximalIdeal D.boundaryNormalization (b l) := by
  obtain ⟨hreg, nb, lb, hnb, hlb, hspan, hdim⟩ := hc.isRegularSystem
  haveI := hreg
  obtain ⟨w, hw, hwe⟩ := h
  obtain ⟨y, hy, t, ht, rfl⟩ := Submodule.mem_sup.1 hw
  have hS : {a : D.boundaryNormalization | (a : E) ∈ Set.range D.n} = Set.range nb := by
    ext a; constructor
    · rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext (by rw [hnb, hi])⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, (hnb i).symm⟩
  rw [hS] at ht
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ht
  let cc : Fin D.numBoundary ⊕ Fin e' → D.boundaryNormalization := Sum.elim (fun i => -a i) (fun l => ⟨b l, hb l⟩)
  have hy' : ∑ i, cc i * Sum.elim nb lb i ∈ maximalIdeal D.boundaryNormalization ^ 2 := by
    have e : ∑ i, cc i * Sum.elim nb lb i = y := by
      apply Subtype.ext
      have ht' := congrArg Subtype.val ha
      push_cast at ht' hwe
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, cc]
      push_cast
      rw [← ht'] at hwe
      simp only [smul_eq_mul] at hwe
      push_cast at hwe
      rw [← sub_eq_iff_eq_add.mpr hwe.symm]
      simp only [hnb, hlb, neg_mul, Finset.sum_neg_distrib]
      ring
    rw [e, ← nonunitSpan_eq_maximalIdeal]; exact hy
  have hsp : Ideal.span (Set.range (Sum.elim nb lb)) = maximalIdeal D.boundaryNormalization := by
    rw [Set.Sum.elim_range]; exact hspan
  have hd : (((Fintype.card (Fin D.numBoundary ⊕ Fin e') : ℕ) : ℕ∞) : WithBot ℕ∞) = ringKrullDim D.boundaryNormalization := by
    simpa [Fintype.card_sum] using hdim
  have := coefficients_mem_maximalIdeal_of_sum_mem_sq (Sum.elim nb lb) hsp hd cc hy'
  intro l
  exact (isInMaximalIdeal_iff (hb l)).2 (this (Sum.inr l))

end Foliation.AllRanks.Local.LieAlgebroid

namespace Foliation.AllRanks.Local.LieAlgebroid
open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing LieAlgebroid Splitting

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

theorem derivation_smul_sum_apply {ι : Type*} (s : Finset ι) (c : ι → E) (X : ι → Derivation k E E) (z : E) :
    (∑ i ∈ s, c i • X i) z = ∑ i ∈ s, c i * X i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]; rfl

theorem isResidue_derivation {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {X : Derivation k E E} (hX : IsFoliationLogDerivation D X) {δ : Derivation k Ω Ω}
    (hδ : IsResidueDerivation D X δ) {z : E} {w : Ω} (h : IsResidue D z w) : IsResidue D (X z) (δ w) := by
  obtain ⟨w', hw'⟩ := exists_isResidue hv (hX.2.1 _ (mem_boundaryNormalization_of_isResidue hv h))
  rwa [hδ.2 z (mem_boundaryNormalization_of_isResidue hv h) w w' h hw']

theorem derivation_sum_mul_expand {e' : ℕ} (nl : Fin e' → E) (Xa : Derivation k E E) (bb : Fin e' → Fin e' → E) (β : Fin e' → E) :
    Xa (∑ l', β l' * nl l') - ∑ p, (Xa (β p) + ∑ l', β l' * bb l' p) * nl p =
      ∑ l', β l' * (Xa (nl l') - ∑ p, bb l' p * nl p) := by
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun p l' => β l' * bb l' p * nl p)]
  have : ∀ l' p, β l' * (bb l' p * nl p) = β l' * bb l' p * nl p := fun _ _ => by ring
  simp only [this]
  have h2 : ∑ x, nl x * Xa (β x) = ∑ x, Xa (β x) * nl x := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h2]
  ring

end Foliation.AllRanks.Local.LieAlgebroid

namespace Foliation.AllRanks.Local.LieAlgebroid
open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing LieAlgebroid Splitting

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

theorem boundary_mem_boundaryNormalization_of_completion {e' : ℕ} {nl : Fin e' → E} {bl : Fin e' → Fin D.numBoundary → ℤ} (hc : IsHomogeneousParameterCompletion D nl bl) (i : Fin D.numBoundary) :
    D.n i ∈ D.boundaryNormalization := by
  obtain ⟨_, nb, _, hnb, _⟩ := hc.isRegularSystem
  rw [← hnb i]; exact (nb i).2

theorem secondNormal_flat {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {e' : ℕ} {nl : Fin e' → E} {bl : Fin e' → Fin D.numBoundary → ℤ}
    (hc : IsHomogeneousParameterCompletion D nl bl) {X : Fin ρ → Derivation k E E} (hX : ∀ j, IsFoliationLogDerivation D (X j)) (hT : ∀ j, PreservesMaxIdeal D (X j))
    {anc : Fin ρ → Derivation k Ω Ω} (hanc : ∀ j, IsResidueDerivation D (X j) (anc j))
    {cst : Fin ρ → Fin ρ → Fin ρ → Ω} (hcst : IsResidueStructureConstants D X cst)
    {B2 : Fin ρ → Matrix (Fin e') (Fin e') Ω} (hB2 : IsConnectionMatrixSecondNormal D X nl B2) (a b : Fin ρ) :
    Statement.entrywiseDeriv (anc a) (B2 b) - Statement.entrywiseDeriv (anc b) (B2 a) + B2 b * B2 a - B2 a * B2 b = ∑ m, cst a b m • B2 m := by
  haveI := isLocalRing_boundaryNormalization hv
  have hn := boundary_mem_boundaryNormalization_of_completion hc
  choose bb hbbO hbbJ hbbR using hB2
  obtain ⟨c, hcO, hbr, hcR⟩ := hcst a b
  ext l p
  let F : Fin ρ → Fin ρ → Fin e' → E := fun x y q => X x (bb y l q) + ∑ l', bb y l l' * bb x l' q
  let G : Fin e' → E := fun q => ∑ m, c m * bb m l q
  have e1 : ∀ x y, MemMaxSqAddBoundary D (X x (X y (nl l)) - ∑ q, F x y q * nl q) := by
    intro x y
    have hsplit : X y (nl l) = (X y (nl l) - ∑ l', bb y l l' * nl l') + ∑ l', bb y l l' * nl l' := by ring
    have hexp := derivation_sum_mul_expand nl (X x) (bb x) (bb y l)
    rw [hsplit, map_add]
    have e : X x (X y (nl l) - ∑ l', bb y l l' * nl l') + X x (∑ l', bb y l l' * nl l') - ∑ q, F x y q * nl q
        = X x (X y (nl l) - ∑ l', bb y l l' * nl l') +
          ∑ l', bb y l l' * (X x (nl l') - ∑ q, bb x l' q * nl q) := by
      rw [← hexp]; ring
    rw [e]
    exact memMaxSqAddBoundary_add (memMaxSqAddBoundary_derivation (hX x) (hT x) hn (hbbJ y l))
      (memMaxSqAddBoundary_sum _ _ fun l' _ => memMaxSqAddBoundary_mul_left (hbbO y l l') (hbbJ x l'))
  have e3 : MemMaxSqAddBoundary D (⁅X a, X b⁆ (nl l) - ∑ q, G q * nl q) := by
    have h3 : ⁅X a, X b⁆ (nl l) - ∑ q, G q * nl q = ∑ m, c m * (X m (nl l) - ∑ q, bb m l q * nl q) := by
      rw [hbr, derivation_smul_sum_apply]
      simp only [G, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (f := fun q m => c m * bb m l q * nl q)]
      simp only [mul_assoc]
    rw [h3]; exact memMaxSqAddBoundary_sum _ _ fun m _ => memMaxSqAddBoundary_mul_left (hcO m) (hbbJ m l)
  have hJ : MemMaxSqAddBoundary D (∑ q, (F a b q - F b a q - G q) * nl q) := by
    have e4 : ∑ q, (F a b q - F b a q - G q) * nl q =
        -((X a (X b (nl l)) - ∑ q, F a b q * nl q) - (X b (X a (nl l)) - ∑ q, F b a q * nl q) -
          (⁅X a, X b⁆ (nl l) - ∑ q, G q * nl q)) := by
      rw [Derivation.commutator_apply]; simp only [sub_mul, Finset.sum_sub_distrib]; ring
    rw [e4]; exact memMaxSqAddBoundary_neg (memMaxSqAddBoundary_sub (memMaxSqAddBoundary_sub (e1 a b) (e1 b a)) e3)
  have hR : ∀ q, IsResidue D (F a b q - F b a q - G q)
      (anc a (B2 b l q) + ∑ l', B2 b l l' * B2 a l' q - (anc b (B2 a l q) + ∑ l', B2 a l l' * B2 b l' q) -
        ∑ m, cst a b m * B2 m l q) := fun q =>
    isResidue_sub hv (isResidue_sub hv (isResidue_add hv (isResidue_derivation hv (hX a) (hanc a) (hbbR b l q))
        (isResidue_sum hv _ _ _ fun l' _ => isResidue_mul hv (hbbR b l l') (hbbR a l' q)))
      (isResidue_add hv (isResidue_derivation hv (hX b) (hanc b) (hbbR a l q))
        (isResidue_sum hv _ _ _ fun l' _ => isResidue_mul hv (hbbR a l l') (hbbR b l' q))))
      (isResidue_sum hv _ _ _ fun m _ => isResidue_mul hv (hcR m) (hbbR m l q))
  have hmax := secondConnection_coefficients_isInMaximalIdeal hc (fun q => F a b q - F b a q - G q) (fun q => mem_boundaryNormalization_of_isResidue hv (hR q)) hJ p
  have h0 := eq_zero_of_isResidue_of_isInMaximalIdeal hv (hR p) hmax
  simp only [Statement.entrywiseDeriv, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  linear_combination h0

end Foliation.AllRanks.Local.LieAlgebroid

namespace Foliation.AllRanks.Local.LieAlgebroid
open Curves.Local.Derivations Curves.Local.NormalModule Polynomial

section NN1

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem aeval_mem_of_le {K L : IntermediateField k Ω} (hKL : K ≤ L) {a : Ω} (ha : a ∈ L) (p : K[X]) :
    aeval a p ∈ L := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [_root_.map_add]; exact L.add_mem hp hq
  | monomial n c =>
    rw [aeval_monomial]
    exact L.mul_mem (hKL c.2) (pow_mem ha n)

theorem der_aeval_sub_mem {K L : IntermediateField k Ω} (hKL : K ≤ L) (D : Derivation k Ω Ω)
    (hD : ∀ c ∈ K, D c ∈ K) {a : Ω} (ha : a ∈ L) (p : K[X]) :
    D (aeval a p) - aeval a (derivative p) * D a ∈ L := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : D (aeval a (p + q)) - aeval a (derivative (p + q)) * D a =
        (D (aeval a p) - aeval a (derivative p) * D a) + (D (aeval a q) - aeval a (derivative q) * D a) := by
      simp only [_root_.map_add]; ring
    rw [e]; exact L.add_mem hp hq
  | monomial n c =>
    have e : D (aeval a (monomial n c)) - aeval a (derivative (monomial n c)) * D a =
        a ^ n * D (c : Ω) := by
      rw [aeval_monomial, derivative_monomial, aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, _root_.map_mul, _root_.map_natCast]
      show (algebraMap K Ω c) * ((n : Ω) * (a ^ (n - 1) * D a)) + a ^ n * D (algebraMap K Ω c) -
        algebraMap K Ω c * (n : Ω) * a ^ (n - 1) * D a = a ^ n * D (c : Ω)
      simp only [IntermediateField.algebraMap_apply]; ring
    rw [e]; exact L.mul_mem (pow_mem ha n) (hKL (hD _ c.2))

theorem derivation_mapsTo_Ka [CharZero k] (K : IntermediateField k Ω) (D : Derivation k Ω Ω)
    (hD : ∀ c ∈ K, D c ∈ K) : ∀ a ∈ algClosureInCompletion K, D a ∈ algClosureInCompletion K := by
  intro a ha
  have hKL : K ≤ algClosureInCompletion K := Curves.Local.Derivations.le_relAlgClosure K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have halg : IsAlgebraic K a := by
    have : a ∈ algebraicClosure K Ω := ha
    exact mem_algebraicClosure_iff.mp this
  have hint : IsIntegral K a := halg.isIntegral
  have hsep : (minpoly K a).Separable := (minpoly.irreducible hint).separable
  have h1 := der_aeval_sub_mem hKL D hD ha (minpoly K a)
  rw [minpoly.aeval, _root_.map_zero, zero_sub] at h1
  have h2 : aeval a (derivative (minpoly K a)) * D a ∈ algClosureInCompletion K := by
    have := (algClosureInCompletion K).neg_mem h1; rwa [neg_neg] at this
  have hne : aeval a (derivative (minpoly K a)) ≠ 0 := hsep.aeval_derivative_ne_zero (minpoly.aeval K a)
  have h3 := (algClosureInCompletion K).div_mem h2 (aeval_mem_of_le hKL ha (derivative (minpoly K a)))
  rwa [mul_div_cancel_left₀ _ hne] at h3

def restrictDerivationToSubfield (L : IntermediateField k Ω) (D : Derivation k Ω Ω) (h : ∀ a ∈ L, D a ∈ L) :
    Derivation k L L where
  toFun a := ⟨D a, h a a.2⟩
  map_add' a b := Subtype.ext (by simp)
  map_smul' c a := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' a b := Subtype.ext (by simp [Derivation.leibniz])

theorem extends_restrictDerivationToSubfield [CharZero k] (K : IntermediateField k Ω) (D : Derivation k Ω Ω)
    (hD : ∀ c ∈ K, D c ∈ K) : ExtendsDerivation (restrictDerivationToSubfield (algClosureInCompletion K) D (derivation_mapsTo_Ka K D hD)) D := fun _ => rfl

variable {K : IntermediateField k Ω}

theorem lieDeriv_mem_normalSubmodule (hbr : ∀ θ θ' : Derivation k Ω Ω, θ ∈ boundedDerivations k Ω → θ' ∈ boundedDerivations k Ω → ⁅θ, θ'⁆ ∈ boundedDerivations k Ω)
    {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} {Dh : Derivation k Ω Ω} (hext : ExtendsDerivation D Dh) (hDD : Dh ∈ boundedDerivations k Ω)
    (ω : DerivationDual k (algClosureInCompletion K) Ω) (hω : ω ∈ normalSubmodule K) : lieDeriv hext ω ∈ normalSubmodule K := by
  unfold normalSubmodule at *
  rw [Submodule.mem_dualAnnihilator] at *
  rintro x ⟨θ, hθ, rfl⟩
  have hb : ⁅Dh, θ⁆ ∈ boundedDerivations k Ω := hbr _ _ hDD hθ
  have e : derivationBracket hext (derivationRestrictKa K θ) = derivationRestrictKa K ⁅Dh, θ⁆ := by
    ext a
    have ha : Dh (a : Ω) = ((D a : algClosureInCompletion K) : Ω) := hext a
    show Dh (θ (a : Ω)) - θ ((D a : algClosureInCompletion K) : Ω) = ⁅Dh, θ⁆ (a : Ω)
    rw [Derivation.commutator_apply, ha]
  rw [lieDeriv_apply, e, hω _ ⟨θ, hθ, rfl⟩, hω _ ⟨_, hb, rfl⟩, _root_.map_zero, sub_zero]

theorem lieDeriv_lie {Da Db : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} {Dha Dhb : Derivation k Ω Ω} (ha : ExtendsDerivation Da Dha)
    (hb : ExtendsDerivation Db Dhb) (hab : ExtendsDerivation ⁅Da, Db⁆ ⁅Dha, Dhb⁆) (ω : DerivationDual k (algClosureInCompletion K) Ω) :
    lieDeriv hab ω = lieDeriv ha (lieDeriv hb ω) - lieDeriv hb (lieDeriv ha ω) := by
  have key : ∀ θ, derivationBracket hab θ = derivationBracket ha (derivationBracket hb θ) - derivationBracket hb (derivationBracket ha θ) := by
    intro θ
    ext h
    simp only [derivationBracket_apply, Derivation.sub_apply, Derivation.commutator_apply, _root_.map_sub]
    ring
  ext θ
  simp only [lieDeriv_apply, LinearMap.sub_apply, key, _root_.map_sub, Derivation.commutator_apply]
  ring

theorem extends_lie {Da Db : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} {Dha Dhb : Derivation k Ω Ω} (ha : ExtendsDerivation Da Dha)
    (hb : ExtendsDerivation Db Dhb) : ExtendsDerivation ⁅Da, Db⁆ ⁅Dha, Dhb⁆ := by
  intro h
  simp only [Derivation.commutator_apply, _root_.map_sub]
  rw [ha, hb, ha, hb]

theorem lieDeriv_sum {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} {Dh : Derivation k Ω Ω} (hext : ExtendsDerivation D Dh) {ι : Type*}
    (s : Finset ι) (f : ι → DerivationDual k (algClosureInCompletion K) Ω) : lieDeriv hext (∑ i ∈ s, f i) = ∑ i ∈ s, lieDeriv hext (f i) :=
  _root_.map_sum (lieDerivHom hext) f s

theorem lieDeriv_coordinates {c2 : ℕ} (om : Fin c2 → DerivationDual k (algClosureInCompletion K) Ω) {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)}
    {Dh : Derivation k Ω Ω} (hext : ExtendsDerivation D Dh) (B : Matrix (Fin c2) (Fin c2) Ω)
    (hB : ∀ l, lieDeriv hext (om l) = ∑ p, B l p • om p) (x : Fin c2 → Ω) :
    lieDeriv hext (∑ p, x p • om p) = ∑ p, (Dh (x p) + ∑ l, x l * B l p) • om p := by
  rw [lieDeriv_sum]
  simp only [lieDeriv_smul, hB, Finset.sum_add_distrib, add_smul, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm (f := fun l p => (x l * B l p) • om p)]

end NN1

end Foliation.AllRanks.Local.LieAlgebroid

namespace Foliation.AllRanks.Local.LieAlgebroid
open Curves.Local.Derivations Curves.Local.NormalModule Splitting

section NN1b

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem derivation_finset_sum_apply {A M : Type*} [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M] [Module k M]
    {ι : Type*} (s : Finset ι) (f : ι → Derivation k A M) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Derivation.add_apply, ih]

theorem lieDeriv_linear_combination {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} {Dh : Derivation k Ω Ω} (hext : ExtendsDerivation D Dh)
    {ι : Type} [Fintype ι] (c : ι → algClosureInCompletion K) (Da : ι → Derivation k (algClosureInCompletion K) (algClosureInCompletion K))
    (Dha : ι → Derivation k Ω Ω) (hexta : ∀ a, ExtendsDerivation (Da a) (Dha a))
    (hDh : Dh = ∑ a, (c a : Ω) • Dha a) (hD : ∀ h, D h = ∑ a, c a * Da a h)
    (hDD : ∀ a, Dha a ∈ boundedDerivations k Ω) (ω : DerivationDual k (algClosureInCompletion K) Ω) (hω : ω ∈ normalSubmodule K) :
    lieDeriv hext ω = ∑ a, (c a : Ω) • lieDeriv (hexta a) ω := by
  have hb : ∀ θ : Derivation k (algClosureInCompletion K) Ω, derivationBracket hext θ =
      ∑ a, (c a : Ω) • derivationBracket (hexta a) θ - ∑ a, θ (c a) • derivationRestrictKa K (Dha a) := by
    intro θ
    ext h
    rw [derivationBracket_apply, hDh, hD h, Derivation.sub_apply, derivation_finset_sum_apply, derivation_finset_sum_apply,
      derivation_finset_sum_apply, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Derivation.smul_apply, derivationBracket_apply, derivationRestrictKa_apply, smul_eq_mul, Derivation.leibniz]
    have e1 : Dha a (h : Ω) = ((Da a h : algClosureInCompletion K) : Ω) := hexta a h
    rw [e1]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
    ring
  ext θ
  rw [lieDeriv_apply, hb θ, map_sub, map_sum, map_sum, LinearMap.sum_apply]
  have h0 : ∀ a, ω (θ (c a) • derivationRestrictKa K (Dha a)) = 0 := by
    intro a
    rw [map_smul]
    have hmem : derivationRestrictKa K (Dha a) ∈ boundedDerivationsRestricted K := Submodule.mem_map_of_mem (hDD a)
    have := (Submodule.mem_dualAnnihilator ω).1 hω _ hmem
    rw [this, smul_zero]
  simp only [h0, Finset.sum_const_zero, sub_zero, hDh, map_smul, LinearMap.smul_apply, smul_eq_mul, lieDeriv_apply]
  rw [derivation_finset_sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul]
  ring

theorem coefficients_eq_of_linearIndependent {c2 : ℕ} {om : Fin c2 → DerivationDual k (algClosureInCompletion K) Ω} (hli : LinearIndependent Ω om)
    {x y : Fin c2 → Ω} (h : ∑ p, x p • om p = ∑ p, y p • om p) : x = y := by
  have := Fintype.linearIndependent_iff.1 hli (x - y) (by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self])
  funext p; exact sub_eq_zero.1 (this p)

theorem firstNormal_flat {ρ c2 : ℕ} {anc : Fin ρ → Derivation k Ω Ω} (hDD : ∀ j, anc j ∈ boundedDerivations k Ω)
    {cst : Fin ρ → Fin ρ → Fin ρ → Ω} (hcK : ∀ a b m, cst a b m ∈ algClosureInCompletion K)
    (hbrk : ∀ a b, ⁅anc a, anc b⁆ = ∑ m, cst a b m • anc m)
    {om : Fin c2 → DerivationDual k (algClosureInCompletion K) Ω} (hom : ∀ a, om a ∈ normalSubmodule K) (hli : LinearIndependent Ω om)
    {B1 : Fin ρ → Matrix (Fin c2) (Fin c2) Ω}
    (hB1 : ∀ j, ∃ (Dj : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (hext : ExtendsDerivation Dj (anc j)),
      ∀ a, lieDeriv hext (om a) = ∑ b, B1 j a b • om b) (a b : Fin ρ) :
    Statement.entrywiseDeriv (anc a) (B1 b) - Statement.entrywiseDeriv (anc b) (B1 a) + B1 b * B1 a - B1 a * B1 b = ∑ m, cst a b m • B1 m := by
  choose Dj hext hL using hB1
  have hab := extends_lie (hext a) (hext b)
  ext i p
  have hc : lieDeriv hab (om i) = ∑ m, cst a b m • lieDeriv (hext m) (om i) := by
    refine lieDeriv_linear_combination hab (fun m => ⟨cst a b m, hcK a b m⟩) Dj anc hext (hbrk a b) ?_ hDD (om i) (hom i)
    intro h
    apply Subtype.ext
    have e := congrArg (fun θ : Derivation k Ω Ω => θ (h : Ω)) (hbrk a b)
    have e2 : ((⁅Dj a, Dj b⁆ h : algClosureInCompletion K) : Ω) = ⁅anc a, anc b⁆ (h : Ω) := (hab h).symm
    rw [e2, e, derivation_finset_sum_apply]
    push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    change cst a b m * anc m (h : Ω) = _
    exact congrArg _ (hext m h)
  have hl := lieDeriv_lie (hext a) (hext b) hab (om i)
  rw [hc, hL b, hL a, lieDeriv_coordinates om (hext a) (B1 a) (hL a), lieDeriv_coordinates om (hext b) (B1 b) (hL b)] at hl
  simp only [hL, Finset.smul_sum, smul_smul] at hl
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib] at hl
  simp only [← Finset.sum_smul, ← sub_smul] at hl
  have := congrFun (coefficients_eq_of_linearIndependent hli hl) p
  simp only [Statement.entrywiseDeriv, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  linear_combination -this

end NN1b

end Foliation.AllRanks.Local.LieAlgebroid

namespace Foliation.AllRanks.Local.LieAlgebroid
open Curves.Local.Derivations Curves.Local.NormalModule Splitting

section NN1c

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem exists_Ka_basis_coordinates {ρ : ℕ} (g : Fin ρ → Ω) :
    ∃ (S : Finset (Module.Basis.ofVectorSpaceIndex (algClosureInCompletion K) Ω)) (c : Module.Basis.ofVectorSpaceIndex (algClosureInCompletion K) Ω →
      Fin ρ → algClosureInCompletion K), ∀ j, g j = ∑ α ∈ S, (c α j : Ω) * Module.Basis.ofVectorSpace (algClosureInCompletion K) Ω α := by
  classical
  let bs := Module.Basis.ofVectorSpace (algClosureInCompletion K) Ω
  refine ⟨Finset.univ.biUnion (fun j => (bs.repr (g j)).support), fun α j => bs.repr (g j) α, fun j => ?_⟩
  have := bs.linearCombination_repr (g j)
  have hsub : (bs.repr (g j)).support ⊆ Finset.univ.biUnion (fun j => (bs.repr (g j)).support) :=
    fun α hα => Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hα⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (bs.repr (g j)) hsub
    (fun i a => a • bs i) (fun i _ => zero_smul _ _)] at this
  conv_lhs => rw [← this]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Algebra.smul_def]; rfl

theorem firstConnection_zero_of_hat_zero {ρ c2 : ℕ} {anc : Fin ρ → Derivation k Ω Ω} (hDD : ∀ j, anc j ∈ boundedDerivations k Ω)
    {om : Fin c2 → DerivationDual k (algClosureInCompletion K) Ω} (hom : ∀ a, om a ∈ normalSubmodule K) (hli : LinearIndependent Ω om)
    {B1 : Fin ρ → Matrix (Fin c2) (Fin c2) Ω}
    (hB1 : ∀ j, ∃ (Dj : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (hext : ExtendsDerivation Dj (anc j)),
      ∀ a, lieDeriv hext (om a) = ∑ b, B1 j a b • om b)
    (g : Fin ρ → Ω) (hg : ∑ j, g j • anc j = 0) : ∑ j, g j • B1 j = 0 := by
  classical
  choose Dj hext hL using hB1
  let bs := Module.Basis.ofVectorSpace (algClosureInCompletion K) Ω
  obtain ⟨S, c, hgdec⟩ := exists_Ka_basis_coordinates (K := K) g
  have hgap : ∀ x : Ω, ∑ j, g j * anc j x = 0 := by
    intro x
    have := congrArg (fun θ : Derivation k Ω Ω => θ x) hg
    simpa only [derivation_finset_sum_apply, Derivation.smul_apply, smul_eq_mul, Derivation.zero_apply] using this
  have hker : ∀ h : algClosureInCompletion K, ∀ α ∈ S, ∑ j, c α j * Dj j h = 0 := by
    intro h
    have e0 : ∑ j, g j * ((Dj j h : algClosureInCompletion K) : Ω) = 0 := by
      rw [← hgap (h : Ω)]
      exact Finset.sum_congr rfl fun j _ => congrArg _ (hext j h).symm
    have e1 : ∑ α ∈ S, (∑ j, c α j * Dj j h) • bs α = 0 := by
      rw [← e0]
      simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
      push_cast
      simp only [hgdec, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => by ring
    exact linearIndependent_iff'.1 bs.linearIndependent S _ e1
  have hT : ∀ ω ∈ normalSubmodule K, ∑ j, g j • lieDeriv (hext j) ω = 0 := by
    intro ω hω
    ext θ
    let e : Fin ρ → Ω := fun j => ∑ α ∈ S, bs α * θ (c α j)
    have hαl : ∀ h : algClosureInCompletion K, ∀ α ∈ S,
        ∑ j, (c α j : Ω) * θ (Dj j h) = -∑ j, ((Dj j h : algClosureInCompletion K) : Ω) * θ (c α j) := by
      intro h α hα
      have := congrArg θ (hker h α hα)
      rw [map_sum, map_zero] at this
      simp only [Derivation.leibniz, Algebra.smul_def, IntermediateField.algebraMap_apply,
        Finset.sum_add_distrib] at this
      linear_combination this
    have hΨ : ∑ j, g j • derivationBracket (hext j) θ = derivationRestrictKa K (∑ j, e j • anc j) := by
      ext h
      rw [derivation_finset_sum_apply, derivationRestrictKa_apply, derivation_finset_sum_apply]
      simp only [Derivation.smul_apply, derivationBracket_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      rw [hgap, zero_sub]
      have c1 : ∑ j, g j * θ (Dj j h) = ∑ α ∈ S, bs α * ∑ j, (c α j : Ω) * θ (Dj j h) := by
        simp only [hgdec, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => by ring
      rw [c1]
      rw [Finset.sum_congr rfl fun α hα => by rw [hαl h α hα]]
      have c2 : ∑ α ∈ S, bs α * -∑ j, ((Dj j h : algClosureInCompletion K) : Ω) * θ (c α j) = -∑ j, e j * anc j (h : Ω) := by
        simp only [e, mul_neg, Finset.sum_neg_distrib, neg_inj, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun α _ => ?_
        have hx := hext j h
        simp only [IntermediateField.algebraMap_apply] at hx
        rw [hx]
        ring
      rw [c2, neg_neg]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, lieDeriv_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, LinearMap.zero_apply]
    have h2 : ∑ j, g j * ω (derivationBracket (hext j) θ) = ω (∑ j, g j • derivationBracket (hext j) θ) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [hgap, h2, hΨ]
    have hmem : derivationRestrictKa K (∑ j, e j • anc j) ∈ boundedDerivationsRestricted K :=
      Submodule.mem_map_of_mem (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hDD j))
    rw [(Submodule.mem_dualAnnihilator ω).1 hω _ hmem, sub_zero]
  ext a b
  have := hT (om a) (hom a)
  simp only [hL, Finset.smul_sum, smul_smul] at this
  rw [Finset.sum_comm] at this
  simp only [← Finset.sum_smul] at this
  have hc := Fintype.linearIndependent_iff.1 hli _ this b
  simpa [Matrix.sum_apply, Matrix.smul_apply] using hc

end NN1c

end Foliation.AllRanks.Local.LieAlgebroid

namespace Foliation.AllRanks.Local.LieAlgebroid
open Curves.Local.Derivations Curves.Local.NormalModule Statement.RationalCharts Slicing LieAlgebroid Splitting

def ConnectionResidueMatricesGraded : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (n ρ : ℕ) (D : UniformizationData k Ω E) (ch : FrameAndBasisChoice D ρ), ch.IsAdmissible n → ImageLiesInContinuous D →
    ∀ B2 : Fin ρ → Matrix (Fin ch.complementLength) (Fin ch.complementLength) Ω, IsConnectionMatrixSecondNormal D ch.basis ch.complement B2 →
      ∀ j l l', ch.complementDegreeClass l' ≠ ch.complementDegreeClass l + ch.basisDegreeClass j → B2 j l l' = 0

theorem normalConnections_of_bracket_and_grading (h2 : ResidueLieAlgebroidStructure.{u}) (hgr : ConnectionResidueMatricesGraded.{u}) : ResidueConnectionsFlat.{u} := by
  intro k Ω E _ _ _ _ _ _ _ n ρ D ch hok hcont anc hanc
  have hv : D.IsValidWithoutGoodOrDensity n ρ := hok.isValid.1.toIsValidWithoutGoodOrDensity
  have h15 : MaxThickTowerDerivationStructure D.residueField ch.frameOfResidueField :=
    (allStatements_of_std D.residueField ch.frameOfResidueField hok.isStandardFrame).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbr : ∀ θ θ' : Derivation k Ω Ω, θ ∈ boundedDerivations k Ω → θ' ∈ boundedDerivations k Ω → ⁅θ, θ'⁆ ∈ boundedDerivations k Ω :=
    fun θ θ' h h' => (h15.2.2.2.2.2.2.2.2 θ θ' h h').1
  have hX : ∀ j, IsFoliationLogDerivation D (ch.basis j) := hok.isHomogeneousBasis.inTTxi
  have hT : ∀ j, PreservesMaxIdeal D (ch.basis j) := fun j => (hcont _ (hX j)).1
  have hom := hok.isFirstNormalBasis

  have hB1ex : ∀ j, ∃ (Dj : Derivation k (algClosureInCompletion D.residueField) (algClosureInCompletion D.residueField)) (hext : ExtendsDerivation Dj (anc j)),
      ∃ B : Matrix (Fin ch.firstNormalRank) (Fin ch.firstNormalRank) Ω, ∀ a, lieDeriv hext (ch.firstNormalBasis a) = ∑ b, B a b • ch.firstNormalBasis b := by
    intro j
    have hKT := TerminalCase.anchor_maps_KT hv (hX j) (hanc j)
    refine ⟨_, extends_restrictDerivationToSubfield D.residueField (anc j) hKT, ?_⟩
    have hs : ∀ a, ∃ c : Fin ch.firstNormalRank → Ω, ∑ b, c b • ch.firstNormalBasis b = lieDeriv (extends_restrictDerivationToSubfield D.residueField (anc j) hKT) (ch.firstNormalBasis a) := by
      intro a
      exact (Submodule.mem_span_range_iff_exists_fun Ω).1
        (hom.2.2 _ (lieDeriv_mem_normalSubmodule hbr _ (hanc j).1 _ (hom.1 a)))
    choose B hB using hs
    exact ⟨B, fun a => (hB a).symm⟩
  choose Dj hext B1 hB1 using hB1ex
  refine ⟨⟨B1, fun j => ⟨Dj j, hext j, hB1 j⟩⟩, ?_, ?_⟩
  ·
    have hs : ∀ j l, ∃ b : Fin ch.complementLength → E, (∀ l', b l' ∈ D.boundaryNormalization) ∧
        MemMaxSqAddBoundary D (ch.basis j (ch.complement l) - ∑ l', b l' * ch.complement l') := fun j l => exists_secondConnection_coefficients hok.isParameterCompletion (hT j) l
    choose b hbO hbJ using hs
    choose w hw using fun j l l' => exists_isResidue hv (hbO j l l')
    exact ⟨w, fun j l => ⟨b j l, hbO j l, hbJ j l, hw j l⟩⟩
  intro bd hbd
  have hancd : ∀ j, IsResidueDerivation D (ch.basis j) (bd.anchor j) := hbd.isResidueDerivation
  have hDD : ∀ j, bd.anchor j ∈ boundedDerivations k Ω := fun j => (hancd j).1
  obtain ⟨-, -, -, hrest, -⟩ := h2 k Ω E n ρ D ch hok hcont
  obtain ⟨hcK, -, -, -, -, hbrk, -⟩ := hrest bd.anchor bd.structureConstants bd.boundaryCoefficients hancd hbd.isStructureConstants hbd.isBoundaryCoefficients
  refine ⟨?_, hgr k Ω E n ρ D ch hok hcont bd.secondConnectionMatrix hbd.isSecondConnection, ?_, ?_, ?_⟩
  · intro j l l'
    obtain ⟨b, -, -, hbR⟩ := hbd.isSecondConnection j l
    exact isResidue_mem_KT (hbR l')
  · intro a b
    exact firstNormal_flat hDD (fun a b m => Curves.Local.Derivations.le_relAlgClosure D.residueField (hcK a b m)) hbrk hom.1 hom.2.1 hbd.isFirstConnection a b
  · intro a b
    exact secondNormal_flat hv hok.isParameterCompletion hX hT hancd hbd.isStructureConstants hbd.isSecondConnection a b
  · intro g hg
    exact firstConnection_zero_of_hat_zero hDD hom.1 hom.2.1 hbd.isFirstConnection g hg

end Foliation.AllRanks.Local.LieAlgebroid

namespace Foliation.AllRanks.Local.LieAlgebroid

theorem normalConnections_of_grading (h2 : ResidueLieAlgebroidStructure.{u}) (hgr : ConnectionResidueMatricesGraded.{u}) : ResidueConnectionsFlat.{u} := normalConnections_of_bracket_and_grading h2 hgr

end Foliation.AllRanks.Local.LieAlgebroid
