import Desingularization.SemistableReduction.LevelSubgroups.CoefficientRetractions

open MvPolynomial

universe u

namespace Desingularization.SemistableReduction.AnalyticFrames.CoefficientRetraction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames

variable {m : ℕ}

theorem stabilizesSpan_image_map_iff {κ κ' R : Type u} [CommRing κ] [CommRing κ'] [CommRing R] (φ : κ' →+* R)
    (ψ : κ →+* κ') (J : Set (MvPolynomial (Fin m) κ)) (g : Matrix (Fin m) (Fin m) R) :
    StabilizesSpan φ (map ψ '' J) g ↔ StabilizesSpan (φ.comp ψ) J g := by
  unfold StabilizesSpan; rw [spanMap_image_map]

theorem totalDegree_map_le {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (g : MvPolynomial (Fin m) R) : (map f g).totalDegree ≤ g.totalDegree :=
  Finset.sup_mono (support_map_subset f g)

theorem boundedTotalDegree_image_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (J : Set (MvPolynomial (Fin m) R)) (hJ : BoundedTotalDegree J) : BoundedTotalDegree (map f '' J) := by
  obtain ⟨N, hN⟩ := hJ
  exact ⟨N, by rintro _ ⟨g, hg, rfl⟩; exact (totalDegree_map_le f g).trans (hN g hg)⟩

theorem map_smul_matrix {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (r : R)
    (A : Matrix (Fin m) (Fin m) R) : (r • A).map f = f r • A.map f :=
  Matrix.map_smul' f r A (map_mul f)

end Desingularization.SemistableReduction.AnalyticFrames.CoefficientRetraction

namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames.CoefficientRetraction

theorem hasCanonicalOfIsPBasis_of_hasCanonicalOfIsSepClosed (p : ℕ) [Fact p.Prime] (hSpec : SeparableSpecialization.{u} p) (hHasCanonicalOfIsSepClosed : HasCanonicalOfIsSepClosed.{u} p) : HasCanonicalOfIsPBasis.{u} p := by
  intro κ _ _ j m u J hu hJ hW
  let Ks := SeparableClosure κ
  let ι := algebraMap κ Ks
  simp only [IsWound, not_forall] at hW
  obtain ⟨γ0, hst, h0, hne⟩ := hW
  obtain ⟨γ', a₀, l₀, hSt', hOP', hne', hcan⟩ := hHasCanonicalOfIsSepClosed Ks m (map ι '' J) (boundedTotalDegree_image_map ι J hJ)
    ⟨γ0, (stabilizesSpan_image_map_iff _ _ _ _).mpr hst, h0, hne⟩
  have hfix : ∀ (σ : Gal(Ks/κ)) (i : ℕ) (a b : Fin m), σ ((γ' a b).coeff i) = (γ' a b).coeff i := by
    intro σ i a b
    have hT : (↑σ : Ks →+* Ks).comp ι = ι := RingHom.ext fun c => σ.commutes c
    have h := hcan Ks (RingHom.id Ks) (σ : Ks →+* Ks) 1
      (isSeparableHom_of_surjective p _ Function.surjective_id) (isSeparableHom_of_surjective p _ σ.surjective)
      (fun a l h => by simp [ne_of_lt h]) (fun a => by simp)
      (by intro G hG; rw [linearSubst_one]; rw [spanMap_image_map, hT] at hG; rw [spanMap_image_map, RingHom.id_comp]; exact hG) i
    have := congrFun (congrFun h a) b
    simpa using this
  have hl : ∀ a b, ∃ q : Polynomial κ, q.map ι = γ' a b := by
    intro a b
    have : γ' a b ∈ Polynomial.lifts ι := by
      rw [Polynomial.lifts_iff_coeff_lifts]; intro n
      exact IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed _).mpr fun σ => hfix σ n a b)
    exact (Polynomial.lifts_iff_set_range _).mp this
  choose γ hγ using hl
  let γm : Matrix (Fin m) (Fin m) (Polynomial κ) := Matrix.of γ
  let ιP := Polynomial.mapRingHom ι
  have hιP : Function.Injective ιP := Polynomial.map_injective ι ι.injective
  have hγ' : γ' = γm.map ιP := by ext1 a b; simp [γm, ιP, hγ]
  have hmapc : ∀ (E : Type u) [Field E] (T : κ →+* E) (φ : Ks →+* E), φ.comp ι = T → ∀ i,
      γ'.map (fun f => φ (f.coeff i)) = γm.map (fun f => T (f.coeff i)) := by
    intro E _ T φ hφ i; ext1 a b
    simp [hγ', γm, ιP, Polynomial.coeff_map, ← hφ]
  have hc0 : ∀ i, (γm.map fun f => f.coeff i).map ι = γ'.map fun f => f.coeff i := by
    intro i; rw [hγ']; ext1 a b; simp [ιP, Polynomial.coeff_map]
  refine ⟨γm, a₀, l₀, ⟨⟨fun a => ?_, fun a l hal => ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · apply hιP; rw [map_one]
    have := hSt'.1.1 a; rw [hγ'] at this; simpa using this
  · apply hιP; rw [map_zero]
    have := hSt'.1.2 a l hal; rw [hγ'] at this; simpa using this
  · intro G hG
    apply mem_spanMap_C_of_map_algebraMap_mem (K := Ks)
    rw [show Polynomial.mapRingHom (algebraMap κ Ks) = ιP from rfl, map_linearSubst, ← hγ',
      ← spanMap_image_map]
    refine hSt'.2 _ ?_
    rw [spanMap_image_map, show (Polynomial.C : Ks →+* _).comp ι = ιP.comp Polynomial.C from
      RingHom.ext fun c => by simp [ιP]]
    exact map_mem_spanMap_comp _ _ _ _ hG
  · apply Matrix.map_injective ι.injective
    dsimp only
    rw [hc0, Matrix.map_one _ (map_zero ι) (map_one ι), hOP'.1]
  · intro i j'
    apply Matrix.map_injective ι.injective
    dsimp only
    rw [Matrix.map_mul, map_smul_matrix, hc0, hc0, hc0, hOP'.2, map_natCast]
  · intro h; apply hne'; rw [hγ', h]; exact Matrix.map_one _ (map_zero ιP) (map_one ιP)
  · intro E _ T₁ T₂ A hS₁ hS₂ hA hdiag hext i
    obtain ⟨φ₁, hsep₁, hφ₁⟩ := hSpec.2.1 κ E T₁ j u hu hS₁
    obtain ⟨φ₂, hsep₂, hφ₂⟩ := hSpec.2.1 κ E T₂ j u hu hS₂
    let ιE := algebraMap E (SeparableClosure E)
    have hc₁ : φ₁.comp ι = ιE.comp T₁ := RingHom.ext hφ₁
    have hc₂ : φ₂.comp ι = ιE.comp T₂ := RingHom.ext hφ₂
    have h := hcan (SeparableClosure E) φ₁ φ₂ (A.map ιE) hsep₁ hsep₂
      (fun a l hal => by simp [hA a l hal]) (fun a => by simpa using hdiag a) ?_ i
    · apply Matrix.map_injective ιE.injective
      rw [hmapc _ _ _ hc₁, hmapc _ _ _ hc₂] at h
      have e1 : ∀ T : κ →+* E, (γm.map fun f => T (f.coeff i)).map ιE =
          γm.map fun f => (ιE.comp T) (f.coeff i) := fun T => by ext1 a b; rfl
      show ((γm.map fun f => T₂ (f.coeff i)) * A).map ιE =
        ((A l₀ l₀ / A a₀ a₀) ^ i • (A * γm.map fun f => T₁ (f.coeff i))).map ιE
      rw [Matrix.map_mul, map_smul_matrix, Matrix.map_mul, e1, e1, map_pow, map_div₀]
      exact h
    · intro G hG
      rw [spanMap_image_map, hc₂] at hG; rw [spanMap_image_map, hc₁]
      induction hG using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, hg, rfl⟩ := hx
        rw [← map_map, ← map_linearSubst]
        exact map_mem_spanMap_comp _ _ _ _ (hext _ (Submodule.subset_span ⟨g, hg, rfl⟩))
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end Desingularization.SemistableReduction.AnalyticFrames
