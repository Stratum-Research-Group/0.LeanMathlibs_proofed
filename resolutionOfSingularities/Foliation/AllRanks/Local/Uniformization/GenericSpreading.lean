import Foliation.AllRanks.Local.Uniformization.NilpotencyAndAdaptedBases
import Foliation.AllRanks.Local.Uniformization.SpreadingStatements
import Foliation.AllRanks.Local.Slicing.LocalizeIndEtale
import Foliation.AllRanks.Local.Slicing.SliceExtensionFreeAtCompletion
import Foliation.AllRanks.Local.Slicing.BoundaryRegularLocal
import Foliation.AllRanks.Local.Slicing.SliceSaturation

universe u

namespace Foliation.AllRanks.Local.Uniformization

open IsLocalRing Statement.RationalCharts GoodLocus Slicing

variable {k E : Type u} [Field k] [Field E] [Algebra k E] {B : Subalgebra k E}

def HoldsGenericallyOn (P : Ideal B) (Φ : Ideal B → Prop) : Prop := ∃ f : B, f ∉ P ∧ ∀ Q : Ideal B, Q.IsPrime → P ≤ Q → f ∉ Q → Φ Q

variable {P : Ideal B}

theorem HoldsGenericallyOn.and (hP : P.IsPrime) {Φ Ψ : Ideal B → Prop} (h : HoldsGenericallyOn P Φ) (h' : HoldsGenericallyOn P Ψ) : HoldsGenericallyOn P fun Q => Φ Q ∧ Ψ Q := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨f * g, fun hm => (hP.mem_or_mem hm).elim hf hg, fun Q hQ hle hn =>
    ⟨h Q hQ hle fun hm => hn (Q.mul_mem_right _ hm), h' Q hQ hle fun hm => hn (Q.mul_mem_left _ hm)⟩⟩

theorem HoldsGenericallyOn.all (hP : P.IsPrime) {ι : Type*} [Fintype ι] {Φ : ι → Ideal B → Prop} (h : ∀ i, HoldsGenericallyOn P (Φ i)) :
    HoldsGenericallyOn P fun Q => ∀ i, Φ i Q := by
  choose f hf h using h
  haveI := hP
  exact ⟨∏ i, f i, fun hm => (Ideal.IsPrime.prod_mem_iff.1 hm).elim fun i hi => hf i hi.2, fun Q hQ hle hn i =>
    h i Q hQ hle fun hm => hn (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem f (Finset.mem_univ i)) hm)⟩

def InMaximalIdealPow (Q : Ideal B) (n : ℕ) (z : E) : Prop :=
  ∃ h : z ∈ localizationAt B Q, ∀ [IsLocalRing (localizationAt B Q)], (⟨z, h⟩ : localizationAt B Q) ∈ maximalIdeal (localizationAt B Q) ^ n

theorem mem_maximalIdeal_locAt_iff {Q : Ideal B} (hQ : Q.IsPrime) [IsLocalRing (localizationAt B Q)] (b : B) :
    (⟨b, le_localizationAt B Q hQ b.2⟩ : localizationAt B Q) ∈ maximalIdeal (localizationAt B Q) ↔ b ∈ Q := by
  letI := (Subalgebra.inclusion (le_localizationAt B Q hQ)).toRingHom.toAlgebra
  haveI := hQ
  haveI := isLocalization_localizationAt B Q hQ
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff (localizationAt B Q) Q b

theorem holdsGenericallyOn_mem_locAt (hP : P.IsPrime) (z : localizationAt B P) : HoldsGenericallyOn P fun Q => (z : E) ∈ localizationAt B Q := by
  obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff B P hP _).1 z.2
  exact ⟨b, hb, fun Q hQ _ hn => (mem_localizationAt_iff B Q hQ _).2 ⟨a, b, hn, e⟩⟩

theorem holdsGenericallyOn_mem_maximalIdeal (hP : P.IsPrime) [IsLocalRing (localizationAt B P)] {z : localizationAt B P} (hz : z ∈ maximalIdeal (localizationAt B P)) :
    HoldsGenericallyOn P fun Q => InMaximalIdealPow Q 1 z := by
  obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff B P hP _).1 z.2
  have hb0 := coe_ne_zero_of_not_mem_prime B P hP hb
  have ha : a ∈ P := (mem_maximalIdeal_locAt_iff hP a).1 (by
    have : (⟨a, le_localizationAt B P hP a.2⟩ : localizationAt B P) = z * ⟨b, le_localizationAt B P hP b.2⟩ := Subtype.ext (by
      show (a : E) = z * b; rw [e, div_mul_cancel₀ _ hb0])
    rw [this]; exact Ideal.mul_mem_right _ _ hz)
  refine ⟨b, hb, fun Q hQ hle hn => ⟨(mem_localizationAt_iff B Q hQ _).2 ⟨a, b, hn, e⟩, ?_⟩⟩
  intro _
  have : (⟨z, (mem_localizationAt_iff B Q hQ _).2 ⟨a, b, hn, e⟩⟩ : localizationAt B Q) = ⟨a, le_localizationAt B Q hQ a.2⟩ *
      ⟨(b : E)⁻¹, (mem_localizationAt_iff B Q hQ _).2 ⟨1, b, hn, by simp⟩⟩ := Subtype.ext (by
    show (z : E) = a * (b : E)⁻¹; rw [e, div_eq_mul_inv])
  rw [pow_one, this]
  exact Ideal.mul_mem_right _ _ ((mem_maximalIdeal_locAt_iff hQ a).2 (hle ha))

theorem holdsGenericallyOn_mem_maximalIdeal_sq (hP : P.IsPrime) [IsLocalRing (localizationAt B P)] {z : localizationAt B P} (hz : z ∈ maximalIdeal (localizationAt B P) ^ 2) :
    HoldsGenericallyOn P fun Q => InMaximalIdealPow Q 2 z := by
  rw [pow_two] at hz
  refine Submodule.mul_induction_on hz (fun u hu v hv => ?_) fun u v hu hv => ?_
  · obtain ⟨f, hf, h⟩ := (holdsGenericallyOn_mem_maximalIdeal hP hu).and hP (holdsGenericallyOn_mem_maximalIdeal hP hv)
    refine ⟨f, hf, fun Q hQ hle hn => ?_⟩
    obtain ⟨⟨h1, h1'⟩, h2, h2'⟩ := h Q hQ hle hn
    refine ⟨mul_mem h1 h2, ?_⟩
    intro _
    rw [pow_two]
    exact Ideal.mul_mem_mul (pow_one (maximalIdeal (localizationAt B Q)) ▸ h1') (pow_one (maximalIdeal (localizationAt B Q)) ▸ h2')
  · obtain ⟨f, hf, h⟩ := HoldsGenericallyOn.and hP hu hv
    refine ⟨f, hf, fun Q hQ hle hn => ?_⟩
    obtain ⟨⟨h1, h1'⟩, h2, h2'⟩ := h Q hQ hle hn
    exact ⟨add_mem h1 h2, add_mem h1' h2'⟩

theorem derivation_mem_ideal_of_generators {N : ℕ} {g : Fin N → E} (hg : Algebra.adjoin k (Set.range g) = B) {Q : Ideal B} (hQ : Q.IsPrime)
    (I : Ideal (localizationAt B Q)) (θ : Derivation k E E) (h : ∀ l, ∃ w ∈ I, θ (g l) = (w : E)) :
    ∀ z ∈ localizationAt B Q, ∃ w ∈ I, θ z = (w : E) := by
  have hB : ∀ z ∈ B, ∃ w ∈ I, θ z = (w : E) := by
    intro z hz
    have hle := le_localizationAt B Q hQ
    rw [← hg] at hz
    have hle' : ∀ x ∈ Algebra.adjoin k (Set.range g), x ∈ localizationAt B Q := fun x hx => hle (hg ▸ hx)
    induction hz using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact h l
    | algebraMap c => exact ⟨0, zero_mem _, θ.map_algebraMap c⟩
    | add x y _ _ h1 h2 =>
      obtain ⟨w, hw, e⟩ := h1
      obtain ⟨w', hw', e'⟩ := h2
      exact ⟨w + w', add_mem hw hw', by rw [map_add, e, e']; rfl⟩
    | mul x y hx hy h1 h2 =>
      obtain ⟨w, hw, e⟩ := h1
      obtain ⟨w', hw', e'⟩ := h2
      exact ⟨⟨x, hle' x hx⟩ * w' + ⟨y, hle' y hy⟩ * w, add_mem (I.mul_mem_left _ hw') (I.mul_mem_left _ hw), by
        rw [Derivation.leibniz, e, e']; rfl⟩
  intro z hz
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff B Q hQ _).1 hz
  obtain ⟨w, hw, e⟩ := hB a a.2
  obtain ⟨w', hw', e'⟩ := hB b b.2
  have hb0 := coe_ne_zero_of_not_mem_prime B Q hQ hb
  let bi : localizationAt B Q := ⟨(b : E)⁻¹, (mem_localizationAt_iff B Q hQ _).2 ⟨1, b, hb, by simp⟩⟩
  refine ⟨bi * w - ⟨_, hz⟩ * bi * w', sub_mem (I.mul_mem_left _ hw) (I.mul_mem_left _ hw'), ?_⟩
  rw [Derivation.leibniz_div, e, e']
  simp only [bi, smul_eq_mul]
  push_cast
  field_simp

def restrictDerivation (S : Subalgebra k E) (θ : Derivation k E E) (h : ∀ z ∈ S, θ z ∈ S) : Derivation k S S :=
  Derivation.mk'
    { toFun := fun z => ⟨_, h z z.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add θ _ _)
      map_smul' := fun c _ => Subtype.ext (θ.map_smul c _) }
    fun _ _ => Subtype.ext (θ.leibniz _ _)

theorem coe_sum_smul_derivation_apply {S : Subalgebra k E} {ι : Type*} [Fintype ι] (e : ι → S) (D : ι → Derivation k S S) (z : S) :
    (((∑ v, e v • D v) z : S) : E) = ∑ v, (e v : E) * (D v z : E) := by
  rw [derivation_finset_sum_apply'']; push_cast; rfl

theorem exists_common_denominator_locAt {Q : Ideal B} (hQ : Q.IsPrime) {ι : Type*} [Fintype ι] (z : ι → localizationAt B Q) :
    ∃ d : B, d ∉ Q ∧ ∃ α : ι → B, ∀ p, (α p : E) = d * (z p : E) := by
  classical
  choose n d hd e using fun p => (mem_localizationAt_iff B Q hQ _).1 (z p).2
  haveI := hQ
  refine ⟨∏ p, d p, fun hm => (Ideal.IsPrime.prod_mem_iff.1 hm).elim fun p hp => hd p hp.2,
    fun p => (∏ q ∈ Finset.univ.erase p, d q) * n p, fun p => ?_⟩
  rw [e, ← Finset.prod_erase_mul _ _ (Finset.mem_univ p)]
  push_cast
  rw [mul_assoc, mul_div_cancel₀ _ (coe_ne_zero_of_not_mem_prime B Q hQ (hd p))]

noncomputable def genericMatrix {R : Type u} [CommRing R] {s c : ℕ} (α : Fin s × Fin c × Fin c → R) :
    Matrix (Fin c) (Fin c) (MvPolynomial (Fin s) R) :=
  ∑ j, Matrix.of fun i l => MvPolynomial.X j * MvPolynomial.C (α (j, i, l))

theorem genericMatrix_pow_eval_eq_zero_iff_isNilpotent {R L : Type u} [CommRing R] [Field L] {s c : ℕ} (α : Fin s × Fin c × Fin c → R) (d0 : R) (φ : R →+* L)
    (cv : Fin s → L) (m : Fin s → Fin c → Fin c → L) (hm : ∀ j i l, φ (α (j, i, l)) = φ d0 * m j i l) (h0 : φ d0 ≠ 0) :
    (∀ p : Fin c × Fin c, MvPolynomial.eval₂ φ cv ((genericMatrix α ^ c) p.1 p.2) = 0) ↔
      IsNilpotent (∑ j, cv j • Matrix.of (m j)) := by
  have e : (MvPolynomial.eval₂Hom φ cv).mapMatrix (genericMatrix α) = φ d0 • ∑ j, cv j • Matrix.of (m j) := by
    ext i l
    simp [genericMatrix, Matrix.sum_apply, hm, Finset.mul_sum, mul_left_comm]
  have e2 : (∀ p : Fin c × Fin c, MvPolynomial.eval₂ φ cv ((genericMatrix α ^ c) p.1 p.2) = 0) ↔
      (∑ j, cv j • Matrix.of (m j)) ^ c = 0 := by
    rw [← smul_eq_zero_iff_right (pow_ne_zero c h0), ← smul_pow, ← e, ← map_pow]
    exact ⟨fun h => Matrix.ext fun i l => h (i, l), fun h p => congrFun (congrFun h p.1) p.2⟩
  rw [e2]
  refine ⟨fun h => ⟨c, h⟩, fun h => ?_⟩
  have := Matrix.aeval_self_charpoly (∑ j, cv j • Matrix.of (m j))
  rwa [sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero, Fintype.card_fin, map_pow,
    Polynomial.aeval_X] at this

noncomputable def residueMap {Q : Ideal B} (hQ : Q.IsPrime) [IsLocalRing (localizationAt B Q)] : B →+* ResidueField (localizationAt B Q) :=
  (residue _).comp (Subalgebra.inclusion (le_localizationAt B Q hQ)).toRingHom

theorem residueMap_eq_zero_iff {Q : Ideal B} (hQ : Q.IsPrime) [IsLocalRing (localizationAt B Q)] (z : B) : residueMap hQ z = 0 ↔ z ∈ Q :=
  (residue_eq_zero_iff _).trans (mem_maximalIdeal_locAt_iff hQ z)

theorem residueMap_of_eq_mul {Q : Ideal B} (hQ : Q.IsPrime) [IsLocalRing (localizationAt B Q)] {α d : B} {z : localizationAt B Q}
    (h : (α : E) = d * (z : E)) : residueMap hQ α = residueMap hQ d * residue _ z :=
  (congrArg (residue _) (Subtype.ext h)).trans (map_mul (residue (localizationAt B Q)) _ _)

set_option synthInstance.maxHeartbeats 200000 in
theorem holdsGenericallyOn_nN (hP : P.IsPrime) [IsLocalRing (localizationAt B P)] {s c : ℕ} (a : Fin s → Fin c → Fin c → localizationAt B P)
    (hN : NoNilpotentIsotropyMatrix a) : HoldsGenericallyOn P fun Q => Q.IsPrime → ∀ [IsLocalRing (localizationAt B Q)] (a' : Fin s → Fin c → Fin c → localizationAt B Q),
      (∀ j i l, (a' j i l : E) = a j i l) → NoNilpotentIsotropyMatrix a' := by
  obtain ⟨d0, hd0, α, hα⟩ := exists_common_denominator_locAt hP fun p : Fin s × Fin c × Fin c => a p.1 p.2.1 p.2.2
  obtain ⟨d1, hd1, hNS⟩ := exists_nonvanishing_of_only_trivial_zero (L := AlgebraicClosure (ResidueField (localizationAt B P))) (residueMap hP)
    (fun y => by
      obtain ⟨z, rfl⟩ := residue_surjective y
      obtain ⟨n, d, hd, e⟩ := (mem_localizationAt_iff B P hP _).1 z.2
      have h0 : residueMap hP d ≠ 0 := fun h => hd ((residueMap_eq_zero_iff hP d).1 h)
      refine ⟨n, d, h0, (eq_div_iff h0).2 ((mul_comm _ _).trans (residueMap_of_eq_mul hP ?_).symm)⟩
      rw [e, mul_div_cancel₀ _ (coe_ne_zero_of_not_mem_prime B P hP hd)])
    (fun p : Fin c × Fin c => (genericMatrix α ^ c) p.1 p.2) fun cv hcv => by
      by_contra hne
      refine hN cv hne ((genericMatrix_pow_eval_eq_zero_iff_isNilpotent α d0 _ cv _ (fun j i l => ?_) ?_).1 hcv)
      · rw [RingHom.comp_apply, RingHom.comp_apply, residueMap_of_eq_mul hP (hα (j, i, l)), map_mul]
      · rw [RingHom.comp_apply, map_ne_zero]; exact fun h => hd0 ((residueMap_eq_zero_iff hP _).1 h)
  refine ⟨d0 * d1, fun h => (hP.mem_or_mem h).elim hd0 fun h => hd1 ((residueMap_eq_zero_iff hP _).2 h),
    fun Q _ hPQ hn hQ _ a' ha' cv hcv hnil => hcv ?_⟩
  have hφ : ∀ z : B, ((algebraMap _ (AlgebraicClosure (ResidueField (localizationAt B Q)))).comp (residueMap hQ)) z = 0 ↔ z ∈ Q :=
    fun z => by rw [RingHom.comp_apply, map_eq_zero, residueMap_eq_zero_iff]
  refine hNS _ _ (fun z hz => (hφ z).2 (hPQ ((residueMap_eq_zero_iff hP z).1 hz))) (fun h => hn (Q.mul_mem_left _ ((hφ _).1 h))) cv
    ((genericMatrix_pow_eval_eq_zero_iff_isNilpotent α d0 _ cv _ (fun j i l => ?_) fun h => hn (Q.mul_mem_right _ ((hφ _).1 h))).2 hnil)
  rw [RingHom.comp_apply, RingHom.comp_apply, residueMap_of_eq_mul hQ (z := a' j i l) (by rw [ha']; exact hα (j, i, l)), map_mul]

theorem free_finite_isStronglyGood_of_adapted_basis {O : Type u} [CommRing O] [Algebra k O] [IsLocalRing O] [IsNoetherianRing O]
    {TT : Submodule O (Derivation k O O)} (hinv : ∀ X ∈ TT, ∀ Y ∈ TT, ⁅X, Y⁆ ∈ TT) {t s c : ℕ}
    (W : Fin t ⊕ Fin s → Derivation k O O) (hsp : TT = Submodule.span O (Set.range W)) (hli : LinearIndependent O W)
    (b : Fin t → O) (hb1 : ∀ i l, W (.inl i) (b l) = if i = l then 1 else 0) (hb2 : ∀ j l, W (.inr j) (b l) = 0)
    (hX : ∀ j z, W (.inr j) z ∈ maximalIdeal O) (f : Fin c → O) (e5 : ∀ i, f i ∈ maximalIdeal O)
    (e6 : ∀ v i, W v (f i) ∈ maximalIdeal O)
    (hf : ∀ b : Fin c → O, ∑ i, b i * f i ∈ maximalIdeal O ^ 2 → ∀ i, b i ∈ maximalIdeal O)
    (a : Fin s → Fin c → Fin c → O) (e7 : ∀ j i, W (.inr j) (f i) - ∑ l, a j i l * f l ∈ maximalIdeal O ^ 2)
    (hN : NoNilpotentIsotropyMatrix a) : Module.Free O TT ∧ Module.Finite O TT ∧ IsStronglyGood TT := by
  classical
  subst hsp
  have hWT : ∀ v, W v ∈ Submodule.span O (Set.range W) := fun v => Submodule.subset_span ⟨v, rfl⟩
  refine ⟨Module.Free.of_basis (Module.Basis.span hli), Module.Finite.span_of_finite _ (Set.finite_range W),
    isStronglyGood_of_independent_mod_sq hinv (X := fun j => W (.inr j)) ⟨fun j => ⟨hWT _, hX j⟩, fun Z hZ => ?_, fun β hβ j => ?_⟩
      (fun i => ⟨e5 i, fun Z hZ => ?_⟩) hf e7 hN⟩
  · obtain ⟨ce, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hZ.1
    refine ⟨fun j => ce (.inr j), ?_⟩
    rw [Fintype.sum_sum_type, add_sub_cancel_right]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul ?_ (hWT _)
    simpa [GoodLocus.derivation_finset_sum_apply, hb1, hb2, Fintype.sum_sum_type] using hZ.2 (b i)
  · obtain ⟨ce, hce, e'⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).1 hβ
    rw [Finsupp.sum_fintype _ _ (by simp)] at e'
    have := Fintype.linearIndependent_iff.1 hli (fun v => ce v - Sum.elim (fun _ => (0 : O)) β v) (by
      simp only [sub_smul, Finset.sum_sub_distrib, e']
      rw [Fintype.sum_sum_type]
      simp) (.inr j)
    rw [show β j = ce (.inr j) from (sub_eq_zero.1 this).symm]; exact hce _
  · obtain ⟨ce, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hZ
    rw [GoodLocus.derivation_finset_sum_apply]
    exact Ideal.sum_mem _ fun v _ => Ideal.mul_mem_left _ (ce v) (e6 v i)

set_option synthInstance.maxHeartbeats 200000 in
theorem isFreeStronglyGoodAt_locAt_of_adapted_derivations {K : IntermediateField k E} {F : Submodule K (Derivation k K K)}
    (hinvF : ∀ θ ∈ extendedFoliation K F, ∀ η ∈ extendedFoliation K F, ⁅θ, η⁆ ∈ extendedFoliation K F) {N : ℕ} {g : Fin N → E}
    (hg : Algebra.adjoin k (Set.range g) = B) {Q : Ideal B} (hQ : Q.IsPrime) [IsLocalRing (localizationAt B Q)]
    [IsNoetherianRing (localizationAt B Q)] {r t s c : ℕ} (x : Fin r → localizationAt B Q) (θ : Fin t ⊕ Fin s → Derivation k E E)
    (hθF : ∀ v, θ v ∈ extendedFoliation K F) (e1 : ∀ v l, θ v (g l) ∈ localizationAt B Q)
    (e2 : ∀ v i, ∃ w ∈ localizationAt B Q, θ v (x i) = w * x i)
    (hgen : ∀ ζ ∈ extendedFoliation K F, (∀ l, ζ (g l) ∈ localizationAt B Q) → (∀ i, ∃ w ∈ localizationAt B Q, ζ (x i) = w * x i) →
      ∃ ce : Fin t ⊕ Fin s → localizationAt B Q, ∀ l, ζ (g l) = ∑ v, (ce v : E) * θ v (g l))
    (hind : ∀ e : Fin t ⊕ Fin s → localizationAt B Q, (∀ l, ∑ v, (e v : E) * θ v (g l) = 0) → ∀ v, (e v : E) = 0)
    (bl : Fin t → Fin N) (hb1 : ∀ i l, θ (.inl i) (g (bl l)) = if i = l then 1 else 0)
    (hb2 : ∀ j l, θ (.inr j) (g (bl l)) = 0) (e4 : ∀ j l, InMaximalIdealPow Q 1 (θ (.inr j) (g l))) (f : Fin c → localizationAt B Q)
    (e5 : ∀ i, f i ∈ maximalIdeal (localizationAt B Q)) (e6 : ∀ v i, InMaximalIdealPow Q 1 (θ v (f i)))
    (hf : ∀ b : Fin c → localizationAt B Q, ∑ i, b i * f i ∈ maximalIdeal (localizationAt B Q) ^ 2 → ∀ i, b i ∈ maximalIdeal (localizationAt B Q))
    (a : Fin s → Fin c → Fin c → localizationAt B Q) (e7 : ∀ j i, InMaximalIdealPow Q 2 (θ (.inr j) (f i) - ∑ l, (a j i l : E) * f l))
    (hN : NoNilpotentIsotropyMatrix a) : IsFreeStronglyGoodAt K F (localizationAt B Q) x := by
  classical
  have hgQ : ∀ l, g l ∈ localizationAt B Q := fun l => le_localizationAt B Q hQ (hg ▸ Algebra.subset_adjoin ⟨l, rfl⟩)
  have hθQ : ∀ v, ∀ z ∈ localizationAt B Q, θ v z ∈ localizationAt B Q := fun v z hz => by
    obtain ⟨w, -, e'⟩ := derivation_mem_ideal_of_generators hg hQ ⊤ (θ v) (fun l => ⟨⟨_, e1 v l⟩, trivial, rfl⟩) z hz
    rw [e']; exact w.2
  obtain ⟨W, hWv⟩ : ∃ W : Fin t ⊕ Fin s → Derivation k (localizationAt B Q) (localizationAt B Q), ∀ v z, (W v z : E) = θ v z :=
    ⟨fun v => restrictDerivation _ (θ v) (hθQ v), fun _ _ => rfl⟩
  have hWT : ∀ v, W v ∈ logFoliationOn K F (localizationAt B Q) x := fun v => Submodule.mem_inf.2 ⟨fun i => by
    obtain ⟨w, hw, e⟩ := e2 v i
    exact Ideal.mem_span_singleton'.2 ⟨⟨w, hw⟩, Subtype.ext (e.symm.trans (hWv v _).symm)⟩,
    θ v, hθF v, fun z => (hWv v z).symm⟩
  have hsp : logFoliationOn K F (localizationAt B Q) x = Submodule.span _ (Set.range W) := by
    refine le_antisymm (fun Z hZ => ?_) (Submodule.span_le.2 (by rintro _ ⟨v, rfl⟩; exact hWT v))
    obtain ⟨hl, ζ, hζF, hζ⟩ := Submodule.mem_inf.1 hZ
    obtain ⟨ce, hce⟩ := hgen ζ hζF (fun l => by rw [hζ ⟨g l, hgQ l⟩]; exact SetLike.coe_mem _) fun i => by
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (hl i)
      exact ⟨w, w.2, by rw [hζ, ← hw, Subalgebra.coe_mul]⟩
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨ce, Derivation.ext fun z => Subtype.ext ?_⟩
    obtain ⟨w, hw, e'⟩ := derivation_mem_ideal_of_generators hg hQ ⊥ (ζ - ∑ v, (ce v : E) • θ v) (fun l => ⟨0, rfl, by
      rw [Derivation.sub_apply, derivation_finset_sum_apply'', hce]
      simp only [Derivation.smul_apply, smul_eq_mul, sub_self, ZeroMemClass.coe_zero]⟩) z z.2
    rw [Derivation.sub_apply, derivation_finset_sum_apply'', show w = 0 from hw, ZeroMemClass.coe_zero, sub_eq_zero,
      hζ] at e'
    rw [coe_sum_smul_derivation_apply, e']
    simp only [hWv, Derivation.smul_apply, smul_eq_mul]
  have hli : LinearIndependent (localizationAt B Q) W := Fintype.linearIndependent_iff.2 fun e he v => Subtype.ext
    (hind e (fun l => by
      have := coe_sum_smul_derivation_apply e W ⟨g l, hgQ l⟩
      rw [he] at this
      simp only [hWv] at this
      exact this.symm) v)
  refine ⟨inferInstance, free_finite_isStronglyGood_of_adapted_basis (isInvolutive_logFoliationOn K F hinvF _ x) W hsp hli (fun l => ⟨g (bl l), hgQ _⟩)
    (fun i l => Subtype.ext ?_) (fun j l => Subtype.ext ((hWv _ _).trans (hb2 j l))) (fun j z => ?_) f e5
    (fun v i => ?_) hf a (fun j i => ?_) hN⟩
  · rw [hWv, hb1]; split_ifs <;> rfl
  · obtain ⟨w, hw, e'⟩ := derivation_mem_ideal_of_generators hg hQ (maximalIdeal _) (θ (.inr j))
      (fun l => ⟨⟨_, (e4 j l).1⟩, pow_one (maximalIdeal (localizationAt B Q)) ▸ (e4 j l).2, rfl⟩) z z.2
    rwa [show W (.inr j) z = w from Subtype.ext ((hWv _ _).trans e')]
  · rw [show W v (f i) = ⟨_, (e6 v i).1⟩ from Subtype.ext (hWv v _)]
    exact pow_one (maximalIdeal (localizationAt B Q)) ▸ (e6 v i).2
  · have e : W (.inr j) (f i) - ∑ l, a j i l * f l = ⟨_, (e7 j i).1⟩ := Subtype.ext (by push_cast; rw [hWv])
    rw [e]; exact (e7 j i).2

end Foliation.AllRanks.Local.Uniformization
