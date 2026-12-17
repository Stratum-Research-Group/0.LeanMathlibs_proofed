import Desingularization.KummerCovers.SetVariablesZero
import Desingularization.KummerCovers.EtaleOfUnramifiedDimension

open MvPolynomial IsLocalRing

universe u

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

variable {O B : Type u} [CommRing O] [CommRing B] [Algebra O B]

abbrev ModelRing (O : Type u) [CommRing O] (r s d : ℕ) (a' : Fin r → ℕ) (ϖ : O) : Type u :=
  ModelPoly O r s ⧸ Ideal.span {modelRel (r := r) s d a' ϖ}

noncomputable def chartHom {r s d : ℕ} (a' : Fin r → ℕ) (ϖ : O) (u : Bˣ) (x : Fin r → B) (y : Fin s → B)
    (v : Fin r → (KummerCover d u)ˣ)
    (hφ : ∀ p ∈ Ideal.span {modelRel s d a' ϖ}, chartMap (algebraMap O B) u x y v p = 0) :
    ModelRing O r s d a' ϖ →+* KummerCover d u :=
  Ideal.Quotient.lift _ (chartMap (algebraMap O B) u x y v) hφ

noncomputable def paramGens (O : Type u) [CommRing O] {r t e d : ℕ} (a' : Fin r → ℕ) (ϖ : O) :
    Fin (r + t) → ModelRing O r (t + e) d a' ϖ :=
  Fin.append (fun i => Ideal.Quotient.mk _ (X (Sum.inl i))) (fun j => Ideal.Quotient.mk _ (X (Sum.inr (Fin.castAdd e j))))

theorem chartMap_rename_natAdd {r t e d : ℕ} (u : Bˣ) (x : Fin r → B) (yp : Fin t → B) (z : Fin e → B)
    (v : Fin r → (KummerCover d u)ˣ) (p : MvPolynomial (Fin e) O) :
    chartMap (algebraMap O B) u x (Fin.append yp z) v (rename (fun k => Sum.inr (Fin.natAdd t k)) p) =
      AdjoinRoot.of _ (aeval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [chartMap]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, hp, rename_X]
    simp [chartMap, Fin.append_right]

theorem comap_chartHom_eq_span_paramGens [IsLocalRing O] {r t e d : ℕ} (hr : 0 < r) (a' : Fin r → ℕ) (ha : ∀ i, 0 < a' i) (hd : 0 < d)
    {ϖ : O} (hϖ : maximalIdeal O = Ideal.span {ϖ}) (u : Bˣ) (x : Fin r → B) (yp : Fin t → B) (z : Fin e → B)
    (v : Fin r → (KummerCover d u)ˣ)
    (hφ : ∀ p ∈ Ideal.span {modelRel (t + e) d a' ϖ}, chartMap (algebraMap O B) u x (Fin.append yp z) v p = 0)
    (𝔭 : Ideal B) (hx : ∀ i, x i ∈ 𝔭) (hy : ∀ j, yp j ∈ 𝔭)
    (hind : ∀ p : MvPolynomial (Fin e) O, aeval z p ∈ 𝔭 → ∀ c, p.coeff c ∈ maximalIdeal O)
    (Q : Ideal (KummerCover d u)) (hQ : Q.comap (algebraMap B (KummerCover d u)) = 𝔭) :
    Q.comap (chartHom a' ϖ u x (Fin.append yp z) v hφ) = Ideal.span (Set.range (paramGens O (e := e) a' ϖ)) := by
  classical
  set S : Set (Fin r ⊕ Fin (t + e)) := Set.range Sum.inl ∪ Sum.inr '' Set.range (Fin.castAdd e) with hSdef
  have hQx : ∀ i, AdjoinRoot.of _ (x i) ∈ Q := fun i => by
    rw [← Ideal.mem_comap, show AdjoinRoot.of (Polynomial.X ^ d - Polynomial.C (u : B)) =
      algebraMap B (KummerCover d u) from rfl, hQ]; exact hx i
  have hQy : ∀ j, AdjoinRoot.of _ (yp j) ∈ Q := fun j => by
    rw [← Ideal.mem_comap, show AdjoinRoot.of (Polynomial.X ^ d - Polynomial.C (u : B)) =
      algebraMap B (KummerCover d u) from rfl, hQ]; exact hy j
  let ρ : ModelPoly O r (t + e) →+* KummerCover d u ⧸ Q :=
    (Ideal.Quotient.mk Q).comp (chartMap (algebraMap O B) u x (Fin.append yp z) v)
  have hS : ∀ j ∈ S, ρ (X j) = 0 := by
    rintro j (⟨i, rfl⟩ | ⟨_, ⟨k, rfl⟩, rfl⟩)
    · simp only [ρ, RingHom.comp_apply, chartMap, coe_eval₂Hom, eval₂_X, Sum.elim_inl,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ (hQx i)
    · simp only [ρ, RingHom.comp_apply, chartMap, coe_eval₂Hom, eval₂_X, Sum.elim_inr,
        Ideal.Quotient.eq_zero_iff_mem, Fin.append_left]
      exact hQy k
  have hcompl : Sᶜ ⊆ Set.range (fun k : Fin e => (Sum.inr (Fin.natAdd t k) : Fin r ⊕ Fin (t + e))) := by
    intro j hj
    rcases j with i | k
    · exact absurd (Or.inl ⟨i, rfl⟩) hj
    · revert hj
      refine Fin.addCases (fun k' hj => ?_) (fun k' _ => ⟨k', rfl⟩) k
      exact absurd (Or.inr ⟨_, ⟨k', rfl⟩, rfl⟩) hj
  have hindρ : ∀ p : ModelPoly O r (t + e), ↑p.vars ⊆ Sᶜ → ρ p = 0 → ∀ c, p.coeff c ∈ maximalIdeal O := by
    intro p hp hρ c
    obtain ⟨p', rfl⟩ := p.exists_rename_eq_of_vars_subset_range _
      (fun a b h => by simpa using h) (hp.trans hcompl)
    have h1 : aeval z p' ∈ 𝔭 := by
      rw [← hQ, Ideal.mem_comap]
      have := Ideal.Quotient.eq_zero_iff_mem.1 hρ
      rwa [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartMap_rename_natAdd] at this
    have h2 := hind p' h1
    classical
    by_cases hc : c ∈ Set.range (Finsupp.mapDomain (fun k : Fin e => (Sum.inr (Fin.natAdd t k) : Fin r ⊕ Fin (t + e))))
    · obtain ⟨c', rfl⟩ := hc
      rw [coeff_rename_mapDomain _ (fun a b h => by simpa using h)]
      exact h2 c'
    · rw [coeff_rename_eq_zero _ _ _ (fun c' hc' => absurd ⟨c', hc'⟩ hc)]
      exact zero_mem _
  have hrel : C ϖ - (-modelRel (t + e) d a' ϖ) ∈ Ideal.span (X '' S : Set (ModelPoly O r (t + e))) := by
    have : C ϖ - (-modelRel (t + e) d a' ϖ) = ∏ i, (X (Sum.inl i) : ModelPoly O r (t + e)) ^ (d * a' i) := by
      simp [modelRel]
    rw [this]
    have h0 : (X (Sum.inl ⟨0, hr⟩) : ModelPoly O r (t + e)) ∈ Ideal.span (X '' S) :=
      Ideal.subset_span ⟨_, Or.inl ⟨_, rfl⟩, rfl⟩
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (X (Sum.inl i) : ModelPoly O r (t + e)) ^ (d * a' i))
      (Finset.mem_univ ⟨0, hr⟩)
    rw [hc]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ h0 _ (Nat.mul_pos hd (ha _)))
  have hker := ker_le_span_vars hϖ S (-modelRel (t + e) d a' ϖ) hrel ρ hS hindρ
  apply le_antisymm
  · intro q hq
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hp : p ∈ RingHom.ker ρ := by
      rw [RingHom.mem_ker]; exact Ideal.Quotient.eq_zero_iff_mem.2 hq
    have := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span {modelRel (t + e) d a' ϖ})) (hker hp)
    rw [Ideal.map_sup, Ideal.span_singleton_neg] at this
    have hz : Ideal.map (Ideal.Quotient.mk (Ideal.span {modelRel (t + e) d a' ϖ}))
        (Ideal.span {modelRel (t + e) d a' ϖ}) = ⊥ := Ideal.map_quotient_self _
    rw [hz, sup_bot_eq, Ideal.map_span] at this
    refine (Ideal.span_mono ?_) this
    rintro _ ⟨_, ⟨j, hjS, rfl⟩, rfl⟩
    rcases hjS with ⟨i, rfl⟩ | ⟨_, ⟨k, rfl⟩, rfl⟩
    · exact ⟨Fin.castAdd t i, by simp [paramGens]⟩
    · exact ⟨Fin.natAdd r k, by simp [paramGens]⟩
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun k => ?_) j
    · simp only [paramGens, Fin.append_left, SetLike.mem_coe, Ideal.mem_comap, chartHom,
        Ideal.Quotient.lift_mk]
      simp only [chartMap, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      exact Ideal.mul_mem_left _ _ (hQx i)
    · simp only [paramGens, Fin.append_right, SetLike.mem_coe, Ideal.mem_comap, chartHom,
        Ideal.Quotient.lift_mk]
      simp only [chartMap, coe_eval₂Hom, eval₂_X, Sum.elim_inr, Fin.append_left]
      exact hQy k

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
