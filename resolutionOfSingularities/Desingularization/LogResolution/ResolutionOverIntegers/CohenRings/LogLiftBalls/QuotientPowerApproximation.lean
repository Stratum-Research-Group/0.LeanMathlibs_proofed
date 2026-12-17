import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TiltCompatibleRoots
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FontaineTheta
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PointOfMultiplicativeSeminorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe u

variable {p : ℕ} [hp : Fact p.Prime]

theorem ringHom_quotient_pow_ext {Λ : Type u} [CommRing Λ] {d : ℕ} {t' : Fin d → Λ} (hFP : IsPBasisPair p t') {D : Type u}
    [CommRing D] (𝔡 : Ideal D) (hfg : 𝔡.FG) (hp𝔡 : (p : D) ∈ 𝔡) (M : ℕ) (f g : Λ →+* D ⧸ 𝔡 ^ M)
    (ht : ∀ i, f (t' i) = g (t' i)) (hI : ∀ x, f x - g x ∈ 𝔡.map (Ideal.Quotient.mk (𝔡 ^ M))) : f = g := by
  set q := Ideal.Quotient.mk (𝔡 ^ M)
  have hnil : (𝔡.map q) ^ M = ⊥ := by rw [← Ideal.map_pow, Ideal.map_quotient_self]
  have hT : FormalEtaleTarget p (𝔡.map q) (𝔡.map q) :=
    ⟨hfg.map q, isAdicComplete_of_pow_eq_bot _ M hnil,
      ⟨1, by rw [pow_one, ← map_natCast q]; exact Ideal.mem_map_of_mem q hp𝔡⟩, le_rfl, isAdicClosed_self _⟩
  exact FormalEtaleLiftUniqueness.formalEtaleLiftUnique p Λ d t' hFP (D ⧸ 𝔡 ^ M) (𝔡.map q) (𝔡.map q) hT f g ht hI

theorem exists_ringHom_eval_sub_mem_pow {Bb : Type u} [CommRing Bb] [CharP Bb p] [PerfectRing Bb p] {Λ : Type u} [CommRing Λ]
    {e m N : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} (hFP : IsPBasisPair p (Fin.append s t)) (ρ : Λ →+* Bb)
    (hρt : ∀ j, ρ (t j) = 0) (Tb : Fin m → Bb) (YB : Fin N → Bb) (M : ℕ) :
    ∃ ιM : MvPolynomial (Fin N) Λ →+* WittVector p Bb ⧸
        (Ideal.span (insert (p : WittVector p Bb) (Set.range fun j => WittVector.teichmuller p (Tb j)))) ^ M,
      ∀ (D : Type u) [CommRing D] (f : Λ →+* D) (θ1 : WittVector p Bb →+* D) (𝔡 : Ideal D), 𝔡.FG →
        (p : D) ∈ 𝔡 → (∀ j, θ1 (WittVector.teichmuller p (Tb j)) ∈ 𝔡) →
        (∀ i, f (s i) = θ1 (WittVector.teichmuller p (ρ (s i)))) →
        (∀ j, f (t j) = θ1 (WittVector.teichmuller p (Tb j))) →
        (∀ x, f x - θ1 (WittVector.teichmuller p (ρ x)) ∈ 𝔡) →
        ∀ g z, Ideal.Quotient.mk _ z = ιM g →
          MvPolynomial.eval₂Hom f (fun k => θ1 (WittVector.teichmuller p (YB k))) g - θ1 z ∈ 𝔡 ^ M := by
  classical
  set W := WittVector p Bb
  set J : Ideal W := Ideal.span (insert (p : W) (Set.range fun j => WittVector.teichmuller p (Tb j))) with hJ
  set q := Ideal.Quotient.mk (J ^ M)
  set dd : Ideal (W ⧸ J ^ M) := J.map q
  have hpJ : (p : W) ∈ J := Ideal.subset_span (Set.mem_insert _ _)
  have hTeichmullerMemJ : ∀ j, WittVector.teichmuller p (Tb j) ∈ J :=
    fun j => Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have hJfg : J.FG := Submodule.fg_span ((Set.finite_range _).insert _)
  have hnil : dd ^ M = ⊥ := by rw [← Ideal.map_pow, Ideal.map_quotient_self]
  have hT : FormalEtaleTarget p dd dd :=
    ⟨hJfg.map q, isAdicComplete_of_pow_eq_bot _ M hnil,
      ⟨1, by rw [pow_one, ← map_natCast q]; exact Ideal.mem_map_of_mem q hpJ⟩, le_rfl, isAdicClosed_self _⟩
  have hfp : ((Ideal.Quotient.mk dd).comp q) (p : W) = 0 := by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_map_of_mem q hpJ
  set ωB := teichmullerRingHom ((Ideal.Quotient.mk dd).comp q) hfp
  set φ0 : Λ →+* (W ⧸ J ^ M) ⧸ dd := ωB.comp ρ
  set a' : Fin (e + m) → W ⧸ J ^ M := Fin.append (fun i => q (WittVector.teichmuller p (ρ (s i))))
    (fun j => q (WittVector.teichmuller p (Tb j)))
  have ha' : ∀ k, Ideal.Quotient.mk dd (a' k) = φ0 (Fin.append s t k) := by
    intro k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [a', Fin.append_left]
      show _ = ωB (ρ (s i))
      rw [teichmullerRingHom_apply]
      rfl
    · simp only [a', Fin.append_right]
      show _ = ωB (ρ (t j))
      rw [hρt, map_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem q (hTeichmullerMemJ j)
  obtain ⟨ιL, hιL1, hιL2⟩ := formalEtaleLiftExists p Λ (e + m) (Fin.append s t) hFP (W ⧸ J ^ M) dd dd hT φ0 a' ha'
  refine ⟨MvPolynomial.eval₂Hom ιL (fun k => q (WittVector.teichmuller p (YB k))), ?_⟩
  intro D _ f θ1 𝔡 hfg hp𝔡 hT𝔡 hfs hft hfρ g z hz
  have hJle : J ≤ 𝔡.comap θ1 := by
    rw [hJ, Ideal.span_le]
    rintro _ (rfl | ⟨j, rfl⟩)
    · show θ1 (p : W) ∈ 𝔡
      rw [map_natCast]; exact hp𝔡
    · exact hT𝔡 j
  have hJM : J ^ M ≤ (𝔡 ^ M).comap θ1 := (Ideal.pow_right_mono hJle M).trans (Ideal.le_comap_pow _ M)
  set θM := Ideal.quotientMap (𝔡 ^ M) θ1 hJM
  have hθM : ∀ y, θM (q y) = Ideal.Quotient.mk _ (θ1 y) := fun y => Ideal.quotientMap_mk
  have hΛ : (Ideal.Quotient.mk (𝔡 ^ M)).comp f = θM.comp ιL := by
    apply ringHom_quotient_pow_ext hFP 𝔡 hfg hp𝔡 M
    · intro k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [RingHom.comp_apply, RingHom.comp_apply, hιL2]
        simp only [a', Fin.append_left, hθM, hfs]
      · rw [RingHom.comp_apply, RingHom.comp_apply, hιL2]
        simp only [a', Fin.append_right, hθM, hft]
    · intro x
      have e1 : ιL x - q (WittVector.teichmuller p (ρ x)) ∈ dd := by
        rw [← Ideal.Quotient.eq]
        have h1 := RingHom.congr_fun hιL1 x
        rw [RingHom.comp_apply] at h1
        rw [h1]
        show ωB (ρ x) = _
        rw [teichmullerRingHom_apply]
        rfl
      have hmap : dd.map θM ≤ 𝔡.map (Ideal.Quotient.mk (𝔡 ^ M)) := by
        rw [Ideal.map_map]
        have hc : θM.comp q = (Ideal.Quotient.mk (𝔡 ^ M)).comp θ1 := RingHom.ext hθM
        rw [hc, ← Ideal.map_map]
        exact Ideal.map_mono (Ideal.map_le_iff_le_comap.2 hJle)
      have e2 : θM (ιL x - q (WittVector.teichmuller p (ρ x))) ∈ 𝔡.map (Ideal.Quotient.mk (𝔡 ^ M)) :=
        hmap (Ideal.mem_map_of_mem θM e1)
      have e3 := Ideal.mem_map_of_mem (Ideal.Quotient.mk (𝔡 ^ M)) (hfρ x)
      have hsplit : ((Ideal.Quotient.mk (𝔡 ^ M)).comp f) x - (θM.comp ιL) x =
          Ideal.Quotient.mk (𝔡 ^ M) (f x - θ1 (WittVector.teichmuller p (ρ x))) -
            θM (ιL x - q (WittVector.teichmuller p (ρ x))) := by
        rw [map_sub, map_sub, hθM]
        simp only [RingHom.comp_apply]
        ring
      rw [hsplit]
      exact Ideal.sub_mem _ e3 e2
  have hP : (Ideal.Quotient.mk (𝔡 ^ M)).comp
        (MvPolynomial.eval₂Hom f (fun k => θ1 (WittVector.teichmuller p (YB k)))) =
      θM.comp (MvPolynomial.eval₂Hom ιL (fun k => q (WittVector.teichmuller p (YB k)))) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      exact RingHom.congr_fun hΛ x
    · intro k
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', hθM]
  have h3 := RingHom.congr_fun hP g
  rw [RingHom.comp_apply, RingHom.comp_apply, ← hz, hθM] at h3
  exact Ideal.Quotient.eq.1 h3

theorem mem_span_of_mk_mem_span {Ω : Type u} [CommRing Ω] (ϖ a : Ω) (hpϖ : ϖ ∣ (p : Ω))
    (h : Ideal.Quotient.mk (Ideal.span {(p : Ω)}) a ∈
      Ideal.span {Ideal.Quotient.mk (Ideal.span {(p : Ω)}) ϖ}) : a ∈ Ideal.span {ϖ} := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
  obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hc
  obtain ⟨d, hd⟩ := hc
  obtain ⟨e, he⟩ := hpϖ
  rw [he] at hd
  rw [Ideal.mem_span_singleton']
  exact ⟨c' - d * e, by linear_combination (-1 : Ω) * hd⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction
