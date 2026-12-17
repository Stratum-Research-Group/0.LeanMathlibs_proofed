import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.NormalizedBlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GradedPieceMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientLogRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdealInvariance
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.TranscendentalLastCoordinate
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']

theorem exists_eq_mul_pow_of_mem_piece_snoc {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : FrameOverBase F₀ l K'} (X'' : FrameOverBase F₀ (l + 1) K'') {T : K''}
    (hv : X''.v = Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T) {d : Fin l → ℤ} {j : ℤ} {x : K''}
    (hx : x ∈ X''.F.G.pc (Fin.snoc d j)) : ∃ c : K', x = algebraMap K' K'' c * T ^ j := by
  obtain ⟨h, rfl⟩ := GradedPieceMonomials.exists_eq_algebraMap_mul_prod_var_of_mem_piece X'' hx
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, hv]
  refine ⟨algebraMap K K' h * ∏ i, X'.v i ^ d i, ?_⟩
  rw [map_mul, map_prod, ← IsScalarTower.algebraMap_apply]
  simp only [map_zpow₀]
  ring

theorem hasWeight_of_mem_piece {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : FrameOverBase F₀ l K'} (X'' : FrameOverBase F₀ (l + 1) K'') {T : K''}
    (hv : X''.v = Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T) {a : Fin (l + 1) → ℤ} {x : K''}
    (hx : x ∈ X''.F.G.pc a) : HasWeight (K' := K') T (a (Fin.last l)) x := by
  rw [← Fin.snoc_init_self a] at hx
  exact exists_eq_mul_pow_of_mem_piece_snoc X'' hv hx

theorem exists_eq_algebraMap_of_mem_piece_zero {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X'' : FrameOverBase F₀ l K'') {x : K''} (hx : x ∈ X''.F.G.pc 0) :
    ∃ h : K, x = algebraMap K K'' h := by
  obtain ⟨h, rfl⟩ := GradedPieceMonomials.exists_eq_algebraMap_mul_prod_var_of_mem_piece X'' hx
  exact ⟨h, by simp⟩

theorem isWeightInvariant_of_isHomogeneous {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : FrameOverBase F₀ l K'} (X'' : FrameOverBase F₀ (l + 1) K'') {T : K''}
    (hv : X''.v = Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T) {A : Subalgebra k K''}
    (hA : X''.F.G.IsHomogeneous A) : IsWeightInvariant (K' := K') T A := by
  intro f hf
  have h1 : f ∈ ⨆ a, X''.F.G.pc a ⊓ Subalgebra.toSubmodule A := hA hf
  rw [Submodule.iSup_eq_span] at h1
  refine Submodule.span_mono ?_ h1
  intro g hg
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hg
  exact ⟨ha.2, _, hasWeight_of_mem_piece X'' hv ha.1⟩

end

section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']

theorem transcendental_last_var {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'') {T : K''}
    (hv : X''.v = Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T) : Transcendental K' T := by
  set s : Set (Fin (l + 1)) := Set.range (Fin.castSucc : Fin l → Fin (l + 1)) with hs
  have hi : Fin.last l ∉ s := by
    rintro ⟨i, hi⟩; exact (Fin.castSucc_lt_last i).ne hi
  have ht := X''.indep.transcendental_adjoin hi
  rw [← IntermediateField.transcendental_adjoin_iff] at ht
  have hTl : X''.v (Fin.last l) = T := by rw [hv]; exact Fin.snoc_last _ _
  rw [hTl] at ht
  set L := IntermediateField.adjoin K (X''.v '' s) with hL
  have hmem : ∀ x : K', algebraMap K' K'' x ∈ L := by
    intro x
    have hx : x ∈ IntermediateField.adjoin K (Set.range X'.v) := by rw [X'.gen]; trivial
    have h2 : (IsScalarTower.toAlgHom K K' K'') x ∈
        (IntermediateField.adjoin K (Set.range X'.v)).map (IsScalarTower.toAlgHom K K' K'') := by
      rw [← SetLike.mem_coe, IntermediateField.coe_map]; exact Set.mem_image_of_mem _ hx
    rw [IntermediateField.adjoin_map] at h2
    have he : (IsScalarTower.toAlgHom K K' K'') '' Set.range X'.v = X''.v '' s := by
      ext y; constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨Fin.castSucc i, ⟨i, rfl⟩, by rw [hv, Fin.snoc_castSucc]; rfl⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨X'.v i, ⟨i, rfl⟩, by rw [hv, Fin.snoc_castSucc]; rfl⟩
    rw [he] at h2
    exact h2
  intro halg
  obtain ⟨p, hp0, hpT⟩ := halg
  let φ : K' →+* L := (algebraMap K' K'').codRestrict L hmem
  apply ht
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpT
  have hc : (algebraMap L K'').comp φ = algebraMap K' K'' := RingHom.ext fun _ => rfl
  rw [hc]; exact hpT

theorem adjoin_last_var_eq_top {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'') {T : K''}
    (hv : X''.v = Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T) :
    IntermediateField.adjoin K' {T} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ IntermediateField.adjoin K (Set.range X''.v) := by rw [X''.gen]; trivial
  have hle : IntermediateField.adjoin K (Set.range X''.v) ≤
      (IntermediateField.adjoin K' {T}).restrictScalars K := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [hv]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]; exact IntermediateField.mem_adjoin_simple_self K' T
    · rw [Fin.snoc_castSucc]; exact IntermediateField.algebraMap_mem (IntermediateField.adjoin K' {T}) (X'.v i)
  exact hle hx

theorem ne_zero_of_transcendental {T : K''} (hT : Transcendental K' T) : T ≠ 0 := by
  rintro rfl; exact hT (isAlgebraic_zero : IsAlgebraic K' (0 : K''))

theorem eq_zero_of_sum_eq_zero_of_hasWeight {T : K''} (hT : Transcendental K' T) {ι : Type*} (s : Finset ι) (w : ι → ℤ)
    (hw : Set.InjOn w s) (x : ι → K'') (hx : ∀ i ∈ s, HasWeight (K' := K') T (w i) (x i))
    (h0 : ∑ i ∈ s, x i = 0) : ∀ i ∈ s, x i = 0 := by
  classical
  have hT0 := ne_zero_of_transcendental hT
  choose! c hc using hx
  set M : ℕ := ∑ i ∈ s, (w i).natAbs with hM
  have hle : ∀ i ∈ s, 0 ≤ w i + M := by
    intro i hi
    have h1 : (w i).natAbs ≤ M := Finset.single_le_sum (f := fun i => (w i).natAbs) (fun _ _ => Nat.zero_le _) hi
    have h2 : -(w i) ≤ ((w i).natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs _
    omega
  set n : ι → ℕ := fun i => (w i + M).toNat with hn
  have hninj : Set.InjOn n s := by
    intro i hi j hj hij
    apply hw hi hj
    have := congrArg (fun m : ℕ => (m : ℤ)) hij
    simp only [hn, Int.toNat_of_nonneg (hle i hi), Int.toNat_of_nonneg (hle j hj)] at this
    omega
  set P : Polynomial K' := ∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ n i with hP
  have hTn : ∀ i ∈ s, T ^ n i = T ^ (M : ℕ) * T ^ w i := by
    intro i hi
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hT0, hn, Int.toNat_of_nonneg (hle i hi)]
    ring_nf
  have hPT : Polynomial.aeval T P = 0 := by
    rw [hP, map_sum]
    have : ∑ i ∈ s, Polynomial.aeval T (Polynomial.C (c i) * Polynomial.X ^ n i) =
        T ^ (M : ℕ) * ∑ i ∈ s, x i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, hTn i hi, hc i hi]
      ring
    rw [this, h0, mul_zero]
  have hP0 : P = 0 := by
    by_contra hne; exact hT ⟨P, hne, hPT⟩
  intro i hi
  have hco := congrArg (fun Q : Polynomial K' => Q.coeff (n i)) hP0
  simp only [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hco
  rw [Finset.sum_eq_single i] at hco
  · rw [hc i hi]; simp only [if_true] at hco; rw [hco, map_zero, zero_mul]
  · intro j hj hji
    rw [if_neg]; intro h; exact hji (hninj hj hi h.symm)
  · intro h; exact absurd hi h

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.TranscendentalLastCoordinate
