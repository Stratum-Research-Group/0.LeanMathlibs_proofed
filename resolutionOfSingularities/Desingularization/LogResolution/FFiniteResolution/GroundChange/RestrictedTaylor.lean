import Desingularization.LogResolution.FFiniteResolution.GroundChange.CompletedCompositum
import Desingularization.LogResolution.PurelyInseparableApproximation.TensorFrobeniusIsometry
import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalityOfLinearDisjoint
import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointsDetermined
import Desingularization.LogResolution.PurelyInseparableApproximation.LinearDisjointFreeExtension
import Desingularization.LogResolution.IsometricExtensions.UniqueTaylorMap
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

section
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.DeckTransformations.FrobeniusSpan Desingularization.LogResolution.ThickLocalUniformization

section
variable {K : Type u} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

theorem inFrobeniusSpan_of_isPBasis {n : ℕ} {y : Fin n → K} (hy : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p y) :
    ∀ D : ℕ, ∀ a : K, InFrobeniusSpan (p ^ D) y a := by
  classical
  intro D
  induction D with
  | zero =>
    intro a
    have h := inFrobeniusSpan_monomial_mul_pow (p := p) (D := 0) (y := y) 0 a
    simpa using h
  | succ D ih =>
    intro a
    obtain ⟨c, hc, -⟩ := hy a
    rw [hc]
    refine inFrobeniusSpan_sum _ _ fun I _ => inFrobeniusSpan_mul ?_ ?_
    · have h := inFrobeniusSpan_monomial_mul_pow (p := p) (D := D + 1) (y := y) (fun m => (I m : ℕ)) 1
      simpa using h
    · obtain ⟨d, hd⟩ := ih (c I)
      have hc2 : c I ^ p = ∑ J, (∏ m, y m ^ (p * (J m : ℕ))) * d J ^ p ^ (D + 1) := by
        rw [hd, sum_pow_char]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [mul_pow, ← Finset.prod_pow, ← pow_mul, pow_succ]
        congr 1
        refine Finset.prod_congr rfl fun m _ => ?_
        rw [← pow_mul, mul_comm]
      rw [hc2]
      exact inFrobeniusSpan_sum _ _ fun J _ => inFrobeniusSpan_monomial_mul_pow _ _

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {n : ℕ} {η : K →ₐ[k] P}
  {Φ : K →ₐ[k] MvPowerSeries (Fin n) P}

private theorem exists_frobeniusSpan_basis_norm_le (vc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (D : ℕ) {y : Fin n → K} (hy : ∀ a : K, InFrobeniusSpan (p ^ D) y a)
    {c₀ : ℝ} (hc : 1 < c₀) :
    ∃ g : (Fin n → Fin (p ^ D)) → K, (∀ a : K, ∃ β' : (Fin n → Fin (p ^ D)) → K, a = ∑ J, g J * β' J ^ p ^ D) ∧
      ∀ Y : (Fin n → Fin (p ^ D)) → P, ∀ J,
        ‖η (g J)‖ * ‖Y J‖ ≤ c₀ * ‖∑ J', Y J' • (boxCoeffs (Φ (g J')) : (Fin n → Fin (p ^ D)) → P)‖ := by
  classical
  have : CharP K p := (RingHom.charP_iff_charP (η : K →+* P) p).2 inferInstance
  obtain ⟨g, α, hα, hb, hσ⟩ := exists_scaled_boxCoeffs_norm_le_norm_sum vc D hc
  have hZ : ∀ Y : (Fin n → Fin (p ^ D)) → P, ∀ J,
      ‖Y J / α J‖ ≤ ‖∑ J', Y J' • (boxCoeffs (Φ (g J')) : (Fin n → Fin (p ^ D)) → P)‖ := fun Y J => by
    have e : ∑ J', (Y J' / α J') • (α J' • (boxCoeffs (Φ (g J')) : (Fin n → Fin (p ^ D)) → P)) =
        ∑ J', Y J' • (boxCoeffs (Φ (g J')) : (Fin n → Fin (p ^ D)) → P) :=
      Finset.sum_congr rfl fun J' _ => by rw [smul_smul, div_mul_cancel₀ _ (hα J')]
    rw [← e]; exact hσ (fun J => Y J / α J) J
  have hii : ∀ Y : (Fin n → Fin (p ^ D)) → P, ∀ J,
      ‖η (g J)‖ * ‖Y J‖ ≤ c₀ * ‖∑ J', Y J' • (boxCoeffs (Φ (g J')) : (Fin n → Fin (p ^ D)) → P)‖ := fun Y J => by
    have h1 := hZ Y J
    have h2 := hb J
    have e : ‖η (g J)‖ * ‖Y J‖ = (‖α J‖ * ‖η (g J)‖) * ‖Y J / α J‖ := by
      rw [norm_div]; field_simp [norm_ne_zero_iff.2 (hα J)]
    rw [e]
    exact mul_le_mul h2 h1 (norm_nonneg _) (by linarith)
  refine ⟨g, exists_eq_sum_mul_pow_of_boxCoeffs_independent vc D hy g fun Y hY => ?_, hii⟩
  funext J
  have := hZ Y J
  rw [hY, norm_zero] at this
  have := norm_le_zero_iff.1 this
  rw [div_eq_zero_iff] at this
  rcases this with h | h
  · exact h
  · exact absurd h (hα J)
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}

private theorem norm_sum_pow_mul_coeff_seriesEmbedding_le (T : UltrametricSetting p η n n' j) (D : ℕ) {ι : Type*} [Fintype ι] (g : ι → K) (w : ι → T.KK)
    (I : Fin n → Fin (p ^ D)) :
    ‖∑ J, (w J : P) ^ p ^ D * coeff (boxExponent I) (T.Φ (g J))‖ ≤ ‖∑ J, η (g J) * (w J : P) ^ p ^ D‖ := by
  classical
  set x : T.KK := ∑ J, (⟨η (g J), T.L_le (g J)⟩ : T.KK) * w J ^ p ^ D
  have hx : (x : P) = ∑ J, η (g J) * (w J : P) ^ p ^ D := by simp [x]
  have hle := T.norm_coeff_taylor_le x (Finsupp.mapDomain Sum.inl (boxExponent I))
  have hco : coeff (Finsupp.mapDomain Sum.inl (boxExponent I)) (T.taylor x) =
      ∑ J, (w J : P) ^ p ^ D * coeff (boxExponent I) (T.Φ (g J)) := by
    simp only [x, map_sum, map_mul, map_pow, T.taylor_map_eq_subst]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Desingularization.LogResolution.DeckTransformations.FrobeniusSpan.coeff_mul_pow_char_pow_of_lt D, coeff_mapDomain_inl_subst_X_inl, T.constantCoeff_taylor, mul_comm]
    intro i
    rcases i with i | i
    · rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]; exact (I i).2
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]; exact pow_pos hp.out.pos D
  rw [hco] at hle
  rw [← hx]; exact hle

variable (T : UltrametricSetting p η n n' j) (D : ℕ)

private lemma norm_mul_le_norm_sum_of_mem_frobeniusPowImage {c₁ : ℝ} (hc : 0 ≤ c₁) (g : (Fin n → Fin (p ^ D)) → K)
    (hii : ∀ Y : (Fin n → Fin (p ^ D)) → P, ∀ J,
        ‖η (g J)‖ * ‖Y J‖ ≤ c₁ * ‖∑ J', Y J' • (boxCoeffs (T.Φ (g J')) : (Fin n → Fin (p ^ D)) → P)‖)
    (Z : (Fin n → Fin (p ^ D)) → P) (hZ : ∀ J, Z J ∈ Desingularization.LogResolution.AlgClosedValuedFields.frobeniusPowImage p D T.KK) (J : Fin n → Fin (p ^ D)) :
    ‖η (g J)‖ * ‖Z J‖ ≤ c₁ * ‖∑ J, η (g J) * Z J‖ := by
  choose w hw hwz using fun J => Desingularization.LogResolution.DeckTransformations.FrobeniusSpan.mem_frobeniusPowImage.1 (hZ J)
  refine (hii Z J).trans (mul_le_mul_of_nonneg_left ?_ hc)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun I => ?_
  have := norm_sum_pow_mul_coeff_seriesEmbedding_le T D g (fun J => ⟨w J, hw J⟩) I
  calc ‖(∑ J', Z J' • (boxCoeffs (T.Φ (g J')) : (Fin n → Fin (p ^ D)) → P)) I‖
      = ‖∑ J, (w J) ^ p ^ D * coeff (boxExponent I) (T.Φ (g J))‖ := by
        simp [boxCoeffs, Finset.sum_apply, hwz]
    _ ≤ ‖∑ J, η (g J) * (w J) ^ p ^ D‖ := this
    _ = ‖∑ J, η (g J) * Z J‖ := by simp [hwz]

private lemma norm_mul_le_mul_norm_sum_of_orthogonal {c₁ C : ℝ} (hc : 0 ≤ c₁) (hC : 0 ≤ C) (g : (Fin n → Fin (p ^ D)) → K)
    (hspan : ∀ a : K, ∃ β' : (Fin n → Fin (p ^ D)) → K, a = ∑ J, g J * β' J ^ p ^ D)
    (hbd : ∀ Z : (Fin n → Fin (p ^ D)) → P, (∀ J, Z J ∈ Desingularization.LogResolution.AlgClosedValuedFields.frobeniusPowImage p D T.KK) → ∀ J,
      ‖η (g J)‖ * ‖Z J‖ ≤ c₁ * ‖∑ J, η (g J) * Z J‖)
    {r' : ℕ} (y' : Fin r' → P) (hy' : ∀ s', y' s' ∈ Desingularization.LogResolution.AlgClosedValuedFields.frobeniusPowImage p D T.KK) (x' : Fin r' → P)
    (hx' : ∀ s', x' s' ∈ η.fieldRange.toSubfield)
    (horth : ∀ α : Fin r' → P, (∀ s', α s' ∈ Desingularization.LogResolution.AlgClosedValuedFields.frobeniusPowImage p D η.fieldRange.toSubfield) → ∀ s',
      ‖α s'‖ * ‖y' s'‖ ≤ C * ‖∑ s'', α s'' * y' s''‖) (s' : Fin r') :
    ‖x' s'‖ * ‖y' s'‖ ≤ C * c₁ * ‖∑ s'', x' s'' * y' s''‖ := by
  classical
  choose h hh using fun s' => mem_fieldRange_iff.1 (hx' s')
  choose β' hβ' using fun s' => hspan (h s')
  have hx : ∀ s', x' s' = ∑ J, η (g J) * η (β' s' J) ^ p ^ D := fun s' => by
    rw [← hh, hβ' s', map_sum]; simp [map_pow]
  set Z : (Fin n → Fin (p ^ D)) → P := fun J => ∑ s'', η (β' s'' J) ^ p ^ D * y' s''
  have hZ : ∀ J, Z J ∈ Desingularization.LogResolution.AlgClosedValuedFields.frobeniusPowImage p D T.KK := fun J => by
    refine Subfield.sum_mem _ fun s'' _ => Subfield.mul_mem _ ?_ (hy' s'')
    exact Desingularization.LogResolution.DeckTransformations.FrobeniusSpan.mem_frobeniusPowImage.2 ⟨_, T.L_le _, rfl⟩
  have htot : ∑ s'', x' s'' * y' s'' = ∑ J, η (g J) * Z J := by
    simp only [hx, Z, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun s'' _ => by ring
  rw [← norm_mul, htot, hx s', Finset.sum_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun J _ => ?_
  have h1 := hbd Z hZ J
  have h2 := horth (fun s'' => η (β' s'' J) ^ p ^ D) (fun s'' => Desingularization.LogResolution.DeckTransformations.FrobeniusSpan.mem_frobeniusPowImage.2 ⟨_, mem_fieldRange_iff.2 ⟨_, rfl⟩, rfl⟩) s'
  rw [norm_mul, norm_mul]
  calc ‖η (g J)‖ * ‖η (β' s' J) ^ p ^ D‖ * ‖y' s'‖ = ‖η (g J)‖ * (‖η (β' s' J) ^ p ^ D‖ * ‖y' s'‖) := by ring
    _ ≤ ‖η (g J)‖ * (C * ‖Z J‖) := by gcongr
    _ = C * (‖η (g J)‖ * ‖Z J‖) := by ring
    _ ≤ C * (c₁ * ‖∑ J, η (g J) * Z J‖) := by gcongr
    _ = _ := by ring

private lemma eq_zero_of_sum_mul_eq_zero {c₁ : ℝ} (g : (Fin n → Fin (p ^ D)) → K)
    (hspan : ∀ a : K, ∃ β' : (Fin n → Fin (p ^ D)) → K, a = ∑ J, g J * β' J ^ p ^ D)
    (hbd : ∀ Z : (Fin n → Fin (p ^ D)) → P, (∀ J, Z J ∈ Desingularization.LogResolution.AlgClosedValuedFields.frobeniusPowImage p D T.KK) → ∀ J,
      ‖η (g J)‖ * ‖Z J‖ ≤ c₁ * ‖∑ J, η (g J) * Z J‖)
    {r' : ℕ} (y' : Fin r' → P) (hy' : ∀ s', y' s' ∈ Desingularization.LogResolution.AlgClosedValuedFields.frobeniusPowImage p D T.KK) (x' : Fin r' → P)
    (hx' : ∀ s', x' s' ∈ η.fieldRange.toSubfield)
    (hind : ∀ α : Fin r' → P, (∀ s', α s' ∈ Desingularization.LogResolution.AlgClosedValuedFields.frobeniusPowImage p D η.fieldRange.toSubfield) →
      ∑ s'', α s'' * y' s'' = 0 → ∀ s', α s' = 0)
    (h0 : ∑ s'', x' s'' * y' s'' = 0) (s' : Fin r') : x' s' = 0 := by
  classical
  choose h hh using fun s' => mem_fieldRange_iff.1 (hx' s')
  choose β' hβ' using fun s' => hspan (h s')
  have hx : ∀ s', x' s' = ∑ J, η (g J) * η (β' s' J) ^ p ^ D := fun s' => by
    rw [← hh, hβ' s', map_sum]; simp [map_pow]
  set Z : (Fin n → Fin (p ^ D)) → P := fun J => ∑ s'', η (β' s'' J) ^ p ^ D * y' s''
  have hZ : ∀ J, Z J ∈ Desingularization.LogResolution.AlgClosedValuedFields.frobeniusPowImage p D T.KK := fun J => by
    refine Subfield.sum_mem _ fun s'' _ => Subfield.mul_mem _ ?_ (hy' s'')
    exact Desingularization.LogResolution.DeckTransformations.FrobeniusSpan.mem_frobeniusPowImage.2 ⟨_, T.L_le _, rfl⟩
  have htot : ∑ s'', x' s'' * y' s'' = ∑ J, η (g J) * Z J := by
    simp only [hx, Z, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun s'' _ => by ring
  rw [hx s']
  refine Finset.sum_eq_zero fun J _ => ?_
  have h1 := hbd Z hZ J
  rw [← htot, h0, norm_zero, mul_zero] at h1
  rcases mul_eq_zero.1 (norm_le_zero_iff.1 (by simpa using h1) : ‖η (g J)‖ * ‖Z J‖ = 0) with h2 | h2
  · rw [norm_eq_zero.1 h2, zero_mul]
  · have := hind (fun s'' => η (β' s'' J) ^ p ^ D) (fun s'' => Desingularization.LogResolution.DeckTransformations.FrobeniusSpan.mem_frobeniusPowImage.2 ⟨_, mem_fieldRange_iff.2 ⟨_, rfl⟩, rfl⟩)
      (norm_eq_zero.1 h2) s'
    rw [this, mul_zero]
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] {η : K →ₐ[k] P} {n n' j m : ℕ} {v : Valuation K NNReal}
  {G : Ground p K v}

theorem exists_inFrobeniusSpan_of_hullSetting [CharP K p] (T : HullSetting p η n n' j m G) (D : ℕ) : ∃ y : Fin n → K, ∀ a : K, InFrobeniusSpan (p ^ D) y a := by
  classical
  obtain ⟨y, hy⟩ := T.ysep
  have e : Fin n ≃ Fin T.l ⊕ Fin m :=
    (finCongr (T.nK.trans (congrArg (· + m) T.l_eqj.symm))).trans finSumFinEquiv.symm
  exact ⟨_, inFrobeniusSpan_of_isPBasis (isPBasis_comp_equiv e hy) D⟩

end

theorem isTensorNormFrobeniusPow {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] : IsTensorNormFrobeniusPow k p := by
  intro K P _ _ _ _ _ η n n' j m v G T _ D
  intro r x y hx hy c hc
  classical
  have : CharP K p := (RingHom.charP_iff_charP (η : K →+* P) p).2 inferInstance
  set L := η.fieldRange.toSubfield with hL
  set c₁ := Real.sqrt c
  have hc₁ : 1 < c₁ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one hc
  have hcc : c₁ * c₁ = c := Real.mul_self_sqrt (by linarith)
  obtain ⟨yy, hyy⟩ := exists_inFrobeniusSpan_of_hullSetting T D
  obtain ⟨g, hspan, hii⟩ := exists_frobeniusSpan_basis_norm_le T.vc D hyy hc₁
  have hbd := norm_mul_le_norm_sum_of_mem_frobeniusPowImage T.toUltrametricSetting D (by linarith) g hii
  have hAL : ∀ z ∈ Desingularization.LogResolution.AlgClosedValuedFields.frobeniusPowImage p D L, z ∈ L := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := Desingularization.LogResolution.DeckTransformations.FrobeniusSpan.mem_frobeniusPowImage.1 hz; exact L.pow_mem hw _
  have hAN : ∀ z ∈ Desingularization.LogResolution.AlgClosedValuedFields.frobeniusPowImage p D L, z ∈ Desingularization.LogResolution.AlgClosedValuedFields.frobeniusPowImage p D T.KK := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := Desingularization.LogResolution.DeckTransformations.FrobeniusSpan.mem_frobeniusPowImage.1 hz
    obtain ⟨h, rfl⟩ := mem_fieldRange_iff.1 hw
    exact Desingularization.LogResolution.DeckTransformations.FrobeniusSpan.mem_frobeniusPowImage.2 ⟨_, T.L_le h, rfl⟩
  set S := ‖∑ s, x s * y s‖ with hSdef
  have hy'mem : ∀ {r' : ℕ} (y' : Fin r' → P) (b : Fin r' → Fin r → P), (∀ s' s, b s' s ∈ Desingularization.LogResolution.AlgClosedValuedFields.frobeniusPowImage p D L) →
      (∀ s', y' s' = ∑ s, b s' s * y s) → ∀ s', y' s' ∈ Desingularization.LogResolution.AlgClosedValuedFields.frobeniusPowImage p D T.KK := fun y' b hb hyb s' => by
    rw [hyb s']
    exact Subfield.sum_mem _ fun s _ => Subfield.mul_mem _ (hAN _ (hb s' s)) (hy s)
  have hx'mem : ∀ {r' : ℕ} (a : Fin r → Fin r' → P), (∀ s s', a s s' ∈ Desingularization.LogResolution.AlgClosedValuedFields.frobeniusPowImage p D L) →
      ∀ s', ∑ s, a s s' * x s ∈ L := fun a ha s' =>
    Subfield.sum_mem _ fun s _ => Subfield.mul_mem _ (hAL _ (ha s s')) (hx s)
  have hswap : ∀ {r' : ℕ} (a : Fin r → Fin r' → P) (y' : Fin r' → P),
      ∑ s', (∑ s, a s s' * x s) * y' s' = ∑ s, x s * ∑ s', a s s' * y' s' := fun a y' => by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  by_cases hS : S = 0
  · obtain ⟨r', y', a, b, ha, hb, hyb, hyy', hind⟩ := hasIndependentSpanningFamily (Desingularization.LogResolution.AlgClosedValuedFields.frobeniusPowImage p D L) y
    refine ⟨r', y', a, hy'mem y' b hb hyb, ha, fun s => ?_, fun s' => ?_⟩
    · rw [← hyy' s, sub_self, norm_zero, zero_mul, hS, mul_zero]
    · have h0 : ∑ s', (∑ s, a s s' * x s) * y' s' = 0 := by
        rw [hswap]
        simp only [← hyy']
        exact norm_eq_zero.1 hS
      rw [eq_zero_of_sum_mul_eq_zero T.toUltrametricSetting D g hspan hbd y' (hy'mem y' b hb hyb) _ (hx'mem a ha) hind h0 s', norm_zero, zero_mul,
        hS, mul_zero]
  · have hS0 : 0 < S := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hS)
    set M := ∑ s, ‖x s‖ + 1
    have hM : 0 < M := by positivity
    have hxM : ∀ s, ‖x s‖ ≤ M := fun s => by
      have := Finset.single_le_sum (f := fun s => ‖x s‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ s)
      linarith
    obtain ⟨r', y', a, b, ha, hb, hyb, hδ, horth⟩ := hasApproxOrthogonalFamily (A := Desingularization.LogResolution.AlgClosedValuedFields.frobeniusPowImage p D L) y (div_pos hS0 hM) hc₁
    have hrem : ∀ s, ‖y s - ∑ s', a s s' * y' s'‖ * ‖x s‖ ≤ S := fun s => by
      calc ‖y s - ∑ s', a s s' * y' s'‖ * ‖x s‖ ≤ S / M * M := by
            gcongr
            · exact hδ s
            · exact hxM s
        _ = S := div_mul_cancel₀ _ hM.ne'
    refine ⟨r', y', a, hy'mem y' b hb hyb, ha, fun s => ?_, fun s' => ?_⟩
    · calc _ ≤ S := hrem s
        _ ≤ c * S := le_mul_of_one_le_left hS0.le (by linarith)
    · have hsum : ‖∑ s', (∑ s, a s s' * x s) * y' s'‖ ≤ S := by
        rw [hswap]
        have e : ∑ s, x s * ∑ s', a s s' * y' s' =
            ∑ s, x s * y s + -∑ s, x s * (y s - ∑ s', a s s' * y' s') := by
          simp only [mul_sub, Finset.sum_sub_distrib]; ring
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
        rw [norm_neg]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hS0.le fun s _ => ?_
        rw [norm_mul, mul_comm]; exact hrem s
      have := norm_mul_le_mul_norm_sum_of_orthogonal T.toUltrametricSetting D (by linarith) (by linarith) g hspan hbd y' (hy'mem y' b hb hyb) _ (hx'mem a ha)
        horth s'
      calc _ ≤ c₁ * c₁ * ‖∑ s', (∑ s, a s s' * x s) * y' s'‖ := this
        _ ≤ c₁ * c₁ * S := by gcongr
        _ = c * S := by rw [hcc]

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
