import Desingularization.SemistableReduction.PthRootSeries.PthPowerSpans
import Desingularization.SemistableReduction.PthRootSeries.IntegralSubstitutions
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs IntermediateField

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.RadicalCoordinates

section
variable {k L L' : Type u} [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L']

lemma aeval_map_equivMap {σ : Type} (B : IntermediateField k L) (e : L ≃ₐ[k] L') (y : σ → L)
    (P : MvPolynomial σ B) :
    MvPolynomial.aeval (fun i => e (y i))
      (MvPolynomial.map (equivMap B (e : L →ₐ[k] L') : B →+* B.map (e : L →ₐ[k] L')) P) =
      e (MvPolynomial.aeval y P) := by
  induction P using MvPolynomial.induction_on with
  | C b => simp
  | add P Q hP hQ =>
    rw [RingHom.map_add, map_add (MvPolynomial.aeval (fun i => e (y i)) :
      MvPolynomial σ (B.map (e : L →ₐ[k] L')) →ₐ[↥(B.map (e : L →ₐ[k] L'))] L'), hP, hQ,
      map_add (MvPolynomial.aeval y : MvPolynomial σ B →ₐ[B] L)]
    exact (e.toRingEquiv.map_add _ _).symm
  | mul_X P i hP => simp only [map_mul, hP, MvPolynomial.map_X, MvPolynomial.aeval_X]

theorem isSeparatingTranscendenceBasisOver_map {σ : Type} {B : IntermediateField k L} {y : σ → L} (e : L ≃ₐ[k] L')
    (hy : IsSeparatingTranscendenceBasisOver B y) : IsSeparatingTranscendenceBasisOver (B.map (e : L →ₐ[k] L')) (fun i => e (y i)) := by
  classical
  set φ := equivMap B (e : L →ₐ[k] L')
  constructor
  · show Function.Injective _
    rw [injective_iff_map_eq_zero]
    intro Q hQ
    set P := MvPolynomial.map (φ.symm : B.map (e : L →ₐ[k] L') →+* B) Q
    have hQP : Q = MvPolynomial.map (φ : B →+* B.map (e : L →ₐ[k] L')) P := by
      rw [MvPolynomial.map_map]
      have : (φ : B →+* B.map (e : L →ₐ[k] L')).comp (φ.symm : B.map (e : L →ₐ[k] L') →+* B) =
          RingHom.id _ := RingHom.ext fun x => φ.apply_symm_apply x
      rw [this, MvPolynomial.map_id]
    rw [hQP, aeval_map_equivMap] at hQ
    have hP : P = 0 := (injective_iff_map_eq_zero _).1 hy.1 _ ((map_eq_zero_iff e e.injective).1 hQ)
    rw [hQP, hP, map_zero]
  · intro g'
    set F₁ := adjoin B (Set.range y)
    set F₂ := adjoin (B.map (e : L →ₐ[k] L')) (Set.range fun i => e (y i))
    have hle : adjoin k ((B : Set L) ∪ Set.range y) ≤
        (F₂.restrictScalars k).comap (e : L →ₐ[k] L') := by
      rw [adjoin_le_iff]
      rintro x (hx | ⟨i, rfl⟩)
      · exact F₂.algebraMap_mem ⟨e x, x, hx, rfl⟩
      · exact subset_adjoin _ _ ⟨i, rfl⟩
    have hmem : ∀ x : F₁, e x ∈ F₂ := fun x => hle (by
      rw [← restrictScalars_adjoin]; exact x.2)
    let ρ : F₁ →+* F₂ := ((e : L →+* L').comp (algebraMap F₁ L)).codRestrict F₂ hmem
    set x := e.symm g'
    have hsep : (minpoly F₁ x).Separable := hy.2 x
    have hroot : Polynomial.aeval (e x) ((minpoly F₁ x).map ρ) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have : (algebraMap F₂ L').comp ρ = (e : L →+* L').comp (algebraMap F₁ L) :=
        RingHom.ext fun _ => rfl
      rw [this]
      calc _ = (e : L →+* L') (Polynomial.eval₂ (algebraMap F₁ L) x (minpoly F₁ x)) :=
            (Polynomial.hom_eval₂ _ _ _ _).symm
        _ = 0 := by rw [← Polynomial.aeval_def, minpoly.aeval, map_zero]
    have := (hsep.map (f := ρ)).of_dvd (minpoly.dvd F₂ (e x) hroot)
    simp only [x, AlgEquiv.apply_symm_apply] at this
    exact this

theorem isFiberSystem_map_algEquiv {P : Type u} [NormedField P] [Algebra k P] {m : ℕ} {B : IntermediateField k L}
    {y : Fin m → L} (e : L ≃ₐ[k] L') {η' : L' →ₐ[k] P} {Ψ : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}
    (h : IsUniversalPolydiscFiber B y (η'.comp (e : L →ₐ[k] L')) Ψ) :
    IsUniversalPolydiscFiber (B.map (e : L →ₐ[k] L')) (fun i => e (y i)) η' (Ψ.comp (e.symm : L' →ₐ[k] L)) := by
  obtain ⟨⟨hc, hcon, hcst⟩, het, huniv⟩ := h
  refine ⟨⟨fun h' => ?_, fun h' I => ?_, fun b hb => ?_⟩, ?_, ?_⟩
  · simpa using hc (e.symm h')
  · simpa using hcon (e.symm h') I
  · obtain ⟨b₀, hb₀, rfl⟩ := hb
    simpa using hcst b₀ hb₀
  · simpa using het
  · intro Q _ _ _ i hi σ' _ Ψ' hΨ'
    have hctr : IsContractivePolydiscMap B (i.comp (η'.comp (e : L →ₐ[k] L'))) (Ψ'.comp (e : L →ₐ[k] L')) := by
      obtain ⟨c1, c2, c3⟩ := hΨ'
      exact ⟨fun h => by simpa using c1 (e h), fun h I => by simpa using c2 (e h) I,
        fun b hb => by simpa using c3 (e b) ⟨b, hb, rfl⟩⟩
    obtain ⟨τ, hτ, hτΨ⟩ := huniv Q i hi σ' (Ψ'.comp (e : L →ₐ[k] L')) hctr
    refine ⟨τ, hτ, fun h' => ?_⟩
    simpa using hτΨ (e.symm h')
end

section
variable {k N M' : Type u} [Field k] [Field N] [Field M'] [Algebra k N] [Algebra k M'] {p : ℕ}
  [hp : Fact p.Prime] [CharP M' p]

theorem exists_derivation_ne_zero_of_pthRoot_not_mem (j : N →ₐ[k] M') (BN : IntermediateField k N) {m : ℕ} {y' : Fin m → M'}
    (hy' : IsSeparatingTranscendenceBasisOver (BN.map j) y') {z : M'} {f : N} (hz : z ^ p = j f) (hzn : z ∉ j.fieldRange) :
    ∃ D : Derivation k N N, (∀ b ∈ BN, D b = 0) ∧ D f ≠ 0 := by
  haveI : CharP N p := (j : N →+* M').charP j.toRingHom.injective p
  by_cases hf : f ∈ mulPthPowersField p BN
  · exfalso; apply hzn
    obtain ⟨r, b, x, hfx⟩ := exists_sum_mul_pow_of_mem_mulPthPowersField p BN hf
    refine mem_of_pow_eq_sum_mul_pow hy' j.fieldRange ?_
      (fun i => (⟨j (b i), b i, (b i).2, rfl⟩ : BN.map j)) (fun i => j (x i))
      (fun i => AlgHom.mem_fieldRange.2 ⟨x i, rfl⟩) ?_
    · rintro _ ⟨b, _, rfl⟩; exact AlgHom.mem_fieldRange.2 ⟨b, rfl⟩
    · rw [hz, hfx, map_sum]; simp [map_mul, map_pow]
  · obtain ⟨D, hD, hDf⟩ := exists_derivation_eq_one_of_not_mem (mulPthPowersField p BN) (pow_mem_mulPthPowersField p BN) hf
    exact ⟨D, fun b hb => hD b (le_mulPthPowersField p BN hb), by rw [hDf]; exact one_ne_zero⟩
end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.RadicalCoordinates
