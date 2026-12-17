import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.LinearPartIdentities
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.PullbackDecomposition
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.exists_decomposition_of_mem_map {S S₁ : Type u} [CommRing S] [CommRing S₁] {I : Ideal S} (e₁ : S₁) (φ : S →+* S₁)
    (hle : I ≤ (Ideal.span {e₁}).comap φ) (J₀ : Ideal (S ⧸ I)) (z : S₁)
    (hz : Ideal.Quotient.mk (Ideal.span {e₁}) z ∈ J₀.map (Ideal.quotientMap (Ideal.span {e₁}) φ hle)) :
    ∃ (K : ℕ) (b : Fin K → S₁) (y : Fin K → S) (e : S₁), (∀ k, Ideal.Quotient.mk I (y k) ∈ J₀) ∧
      z = ∑ k, b k * φ (y k) + e * e₁ := by
  have hz' : Ideal.Quotient.mk (Ideal.span {e₁}) z ∈ Submodule.span (S₁ ⧸ Ideal.span {e₁})
      (⇑(Ideal.quotientMap (Ideal.span {e₁}) φ hle) '' (J₀ : Set (S ⧸ I))) := hz
  rw [Submodule.mem_span_set'] at hz'
  obtain ⟨K, c, g, hsum⟩ := hz'
  have hg : ∀ k, ∃ w : S, Ideal.Quotient.mk I w ∈ J₀ ∧
      Ideal.quotientMap (Ideal.span {e₁}) φ hle (Ideal.Quotient.mk I w) = (g k : S₁ ⧸ Ideal.span {e₁}) := by
    intro k
    obtain ⟨w', hw', hq⟩ := (g k).2
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w'
    exact ⟨w, hw', hq⟩
  choose y hy hqy using hg
  have hc : ∀ k, ∃ b : S₁, Ideal.Quotient.mk (Ideal.span {e₁}) b = c k :=
    fun k => Ideal.Quotient.mk_surjective _
  choose b hb using hc
  have hmk : Ideal.Quotient.mk (Ideal.span {e₁}) z = Ideal.Quotient.mk _ (∑ k, b k * φ (y k)) := by
    rw [← hsum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_eq_mul, map_mul, hb, ← hqy, Ideal.quotientMap_mk]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hmk
  obtain ⟨e, he⟩ := hmk
  exact ⟨K, b, y, e, hy, by rw [he]; ring⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.jetMatrixFamily {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)) {κ : Type} (g : κ → S) (s : κ → WittVector p O) :
    Matrix κ (Fin n) (WittVector p O) :=
  Matrix.of fun k i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (g k) i - s k * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (C.equation p) i

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.pullback_decomposition {n n₁ m N : ℕ} {S S₁ : Type u} [CommRing S] [CommRing S₁] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n₁ S₁)
    (φ : S →+* S₁) (ι : Fin n ↪ Fin n₁) (ht : ∀ i, φ (C.coord i) = C₁.coord (ι i)) (hxs : C₁.xs = C.xs.map ι)
    (hFF : φ (C.equation p) = C₁.equation p) (hle : Ideal.span {C.equation p} ≤ (Ideal.span {C₁.equation p}).comap φ)
    (j : S →+* WittVector p O) (j₁ : S₁ →+* WittVector p O) (hj : j₁.comp φ = j)
    (Jg : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (Jg₁ : S₁ →+* MvPowerSeries (Fin n₁) (WittVector p O)) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg) (hG₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C₁ j₁ Jg₁)
    (J₀ : Ideal (S ⧸ Ideal.span {C.equation p})) (T T₁ U : WittVector p O) (hTU : T₁ ^ (N - 1) = T ^ (N - 1) * U)
    (Z : Prop) (g₁ : Fin (m + 1) → S₁) (rr₁ ss₁ : Fin (m + 1) → WittVector p O)
    (hmem : ∀ a, Ideal.Quotient.mk _ (g₁ a) ∈ J₀.map (Ideal.quotientMap _ φ hle))
    (hdec₁ : ∀ a, j₁ (g₁ a) = T₁ ^ (N - 1) * rr₁ a + ss₁ a * j₁ (C₁.equation p)) (hZ : Z → rr₁ = 0)
    (hdec : ∀ y : S, Ideal.Quotient.mk _ y ∈ J₀ → ∃ r s : WittVector p O,
      j y = T ^ (N - 1) * r + s * j (C.equation p) ∧ (Z → r = 0)) :
    ∃ (K : ℕ) (B : Matrix (Fin (m + 1)) (Fin K) (WittVector p O)) (g : Fin K → S) (r s : Fin K → WittVector p O)
      (E F : Matrix (Fin (m + 1)) (Fin n₁) (WittVector p O)),
      (∀ k, Ideal.Quotient.mk _ (g k) ∈ J₀) ∧ (∀ k, j (g k) = T ^ (N - 1) * r k + s k * j (C.equation p)) ∧
      (Z → (∀ k, r k = 0) ∧ E = 0) ∧
      (∀ a, T₁ ^ (N - 1) * rr₁ a = T ^ (N - 1) * ∑ k, B a k * r k) ∧
      ∀ a i', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix C₁ Jg₁ g₁ ss₁ a i' = (B * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.jetMatrixFamily C Jg g s : Matrix (Fin K) (Fin n) (WittVector p O)) *
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι : Matrix (Fin n) (Fin n₁) (WittVector p O)) : Matrix (Fin K) (Fin n₁) (WittVector p O))) a i' +
        T ^ (N - 1) * E a i' + j (C.equation p) * F a i' := by
  classical
  have hjs : ∀ s, j₁ (φ s) = j s := fun s => by rw [← hj]; rfl
  have hξ : j₁ (C₁.equation p) = j (C.equation p) := by rw [← hFF, hjs]
  have hrow := fun a => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.exists_decomposition_of_mem_map (C₁.equation p) φ hle J₀ (g₁ a) (hmem a)
  choose K b y e hy hg using hrow
  have hd := fun a k => hdec (y a k) (hy a k)
  choose r s hrs hrZ using hd
  let κ := (Σ a : Fin (m + 1), Fin (K a)) ⊕ Fin (m + 1)
  let x : Fin (m + 1) → WittVector p O := fun a => ∑ k, j₁ (b a k) * s a k + j₁ (e a) - ss₁ a
  let y' : Fin (m + 1) → WittVector p O := fun a => U * rr₁ a - ∑ k, j₁ (b a k) * r a k
  let gκ : κ → S := Sum.elim (fun q => y q.1 q.2) (fun _ => C.equation p)
  let rκ : κ → WittVector p O := Sum.elim (fun q => r q.1 q.2) y'
  let sκ : κ → WittVector p O := Sum.elim (fun q => s q.1 q.2) (fun a => 1 - x a)
  let B : Matrix (Fin (m + 1)) κ (WittVector p O) :=
    fun a => Sum.elim (fun q => if q.1 = a then j₁ (b q.1 q.2) else 0)
      (fun a' => if a' = a then 1 else 0)
  let E : Matrix (Fin (m + 1)) (Fin n₁) (WittVector p O) := fun a i' => ∑ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ (b a k) i' * r a k
  let F : Matrix (Fin (m + 1)) (Fin n₁) (WittVector p O) :=
    fun a i' => ∑ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ (b a k) i' * s a k + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ (e a) i'
  have sumB : ∀ a (v : κ → WittVector p O),
      ∑ q, B a q * v q = ∑ k, j₁ (b a k) * v (Sum.inl ⟨a, k⟩) + v (Sum.inr a) := by
    intro a v
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    congr 1
    · rw [Finset.sum_eq_single a]
      · simp [B]
      · intro a' _ ha'; simp [B, ha']
      · simp
    · rw [Finset.sum_eq_single a]
      · simp [B]
      · intro a' _ ha'; simp [B, ha']
      · simp
  have hxy : ∀ a, x a * j (C.equation p) = T ^ (N - 1) * y' a := by
    intro a
    have h1 := hdec₁ a
    rw [hg a, map_add, map_sum, map_mul, hξ, hTU] at h1
    simp only [map_mul, hjs, hrs] at h1
    have expand : ∑ k, j₁ (b a k) * (T ^ (N - 1) * r a k + s a k * j (C.equation p)) =
        T ^ (N - 1) * ∑ k, j₁ (b a k) * r a k + (∑ k, j₁ (b a k) * s a k) * j (C.equation p) := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [x, y']
    linear_combination h1 - expand
  have P1 : ∀ q, Ideal.Quotient.mk _ (gκ q) ∈ J₀ := by
    rintro (⟨a, k⟩ | a)
    · exact hy a k
    · simp only [gκ, Sum.elim_inr]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
      exact J₀.zero_mem
  have P2 : ∀ q, j (gκ q) = T ^ (N - 1) * rκ q + sκ q * j (C.equation p) := by
    rintro (⟨a, k⟩ | a)
    · exact hrs a k
    · simp only [gκ, rκ, sκ, Sum.elim_inr]
      linear_combination hxy a
  have P3 : Z → (∀ q, rκ q = 0) ∧ E = 0 := by
    intro hz
    have hr0 : ∀ a k, r a k = 0 := fun a k => hrZ a k hz
    refine ⟨?_, ?_⟩
    · rintro (⟨a, k⟩ | a)
      · exact hr0 a k
      · simp [rκ, y', hr0, hZ hz]
    · ext a i'
      simp [E, hr0]
  have P4 : ∀ a, T₁ ^ (N - 1) * rr₁ a = T ^ (N - 1) * ∑ q, B a q * rκ q := by
    intro a
    rw [sumB, hTU]
    simp only [rκ, y', Sum.elim_inl, Sum.elim_inr]
    ring
  have P5 : ∀ a i', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix C₁ Jg₁ g₁ ss₁ a i' =
      ∑ q, B a q * (∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.jetMatrixFamily C Jg gκ sκ q i * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι i i') +
      T ^ (N - 1) * E a i' + j (C.equation p) * F a i' := by
    intro a i'
    have hLy : ∀ z i', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ (φ z) i' = ∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg z i * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι i i' :=
      fun z i' => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_pullback C C₁ φ ι ht hxs j j₁ hj Jg Jg₁ hG hG₁ z i'
    have hLF : ∀ i', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ (C₁.equation p) i' = ∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (C.equation p) i * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι i i' := by
      intro i'; rw [← hFF]; exact hLy _ i'
    have hM : ∀ q, (∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.jetMatrixFamily C Jg gκ sκ q i * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι i i') =
        (∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (gκ q) i * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι i i') - sκ q * ∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (C.equation p) i * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι i i' := by
      intro q
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.jetMatrixFamily, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    rw [sumB]
    simp only [hM, gκ, sκ, Sum.elim_inl, Sum.elim_inr]
    have hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ (g₁ a) i' = ∑ k, (j₁ (b a k) * (∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (y a k) i * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι i i') +
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ (b a k) i' * (T ^ (N - 1) * r a k + s a k * j (C.equation p))) +
        (j₁ (e a) * (∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (C.equation p) i * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι i i') + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ (e a) i' * j (C.equation p)) := by
      rw [hg a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_sum, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_mul hG₁.1, hLF, hξ]
      refine congrArg (· + _) (Finset.sum_congr rfl fun k _ => ?_)
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_mul hG₁.1, hLy, hjs, hrs]
    have hk : ∀ k, j₁ (b a k) * (∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (y a k) i * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι i i') +
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ (b a k) i' * (T ^ (N - 1) * r a k + s a k * j (C.equation p)) =
        j₁ (b a k) * ((∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (y a k) i * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι i i') -
          s a k * ∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (C.equation p) i * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι i i') +
        T ^ (N - 1) * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ (b a k) i' * r a k) + j (C.equation p) * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ (b a k) i' * s a k) +
        j₁ (b a k) * s a k * ∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (C.equation p) i * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι i i' := fun k => by ring
    have hjm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix C₁ Jg₁ g₁ ss₁ a i' = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ (g₁ a) i' - ss₁ a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ (C₁.equation p) i' := rfl
    rw [hjm, hL, hLF, Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [E, F, x]
    ring
  let e' := Fintype.equivFin κ
  refine ⟨Fintype.card κ, Matrix.of fun a k => B a (e'.symm k), gκ ∘ e'.symm, rκ ∘ e'.symm, sκ ∘ e'.symm, E, F,
    fun k => P1 _, fun k => P2 _, fun hz => ⟨fun k => (P3 hz).1 _, (P3 hz).2⟩, fun a => ?_, fun a i' => ?_⟩
  · rw [P4 a]
    congr 1
    exact (Equiv.sum_comp e'.symm (fun q => B a q * rκ q)).symm
  · rw [P5 a i', Matrix.mul_apply]
    congr 2
    refine (Equiv.sum_comp e'.symm
      (fun q => B a q * (∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.jetMatrixFamily C Jg gκ sκ q i * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι i i'))).symm.trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, Matrix.of_apply]
    rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.PullbackDecomposition
