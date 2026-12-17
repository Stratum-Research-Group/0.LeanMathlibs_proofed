import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.CompletedBaseChangeToricFPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricFPairLocalizationAway
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SubalgebraToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
universe w
open scoped TensorProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

section
variable {B : Type*} [CommRing B] (J : Ideal B) (hJ : J.FG)
include hJ

theorem exists_sub_algebraMap_mem_map_pow (n : ℕ) (s : AdicCompletion J B) :
    ∃ b : B, s - algebraMap B (AdicCompletion J B) b ∈ (J.map (algebraMap B (AdicCompletion J B))) ^ n := by
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval J B n s)
  exact ⟨b, FrobeniusIdealRefinement.sub_algebraMap_mem_of_eval_eq J hJ s b hb.symm⟩

theorem mem_pow_of_algebraMap_mem_map_pow (n : ℕ) (b : B)
    (h : algebraMap B (AdicCompletion J B) b ∈ (J.map (algebraMap B (AdicCompletion J B))) ^ n) : b ∈ J ^ n := by
  have h2 := FrobeniusIdealRefinement.eval_eq_zero_of_mem_map_pow J hJ _ h
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.eval_of, Submodule.mkQ_apply, Algebra.algebraMap_self,
    RingHom.id_apply, Submodule.Quotient.mk_eq_zero] at h2
  simpa [Ideal.smul_eq_mul, Ideal.mul_top] using h2

theorem exists_sub_algebraMap_mem_map_of_pow_le {I : Ideal B} {N : ℕ} (hI : J ^ N ≤ I) (s : AdicCompletion J B) :
    ∃ b : B, s - algebraMap B _ b ∈ I.map (algebraMap B (AdicCompletion J B)) := by
  obtain ⟨b, hb⟩ := exists_sub_algebraMap_mem_map_pow J hJ N s
  refine ⟨b, ?_⟩
  have : (J.map (algebraMap B (AdicCompletion J B))) ^ N ≤ I.map (algebraMap B _) := by
    rw [← Ideal.map_pow]; exact Ideal.map_mono hI
  exact this hb

def adicNeighborhoodIdeal (I : Ideal B) (N : ℕ) : Ideal (AdicCompletion J B) where
  carrier := {x | ∃ b ∈ I, x - algebraMap B _ b ∈ (J.map (algebraMap B (AdicCompletion J B))) ^ N}
  add_mem' := by
    rintro x y ⟨a, ha, hxa⟩ ⟨b, hb, hyb⟩
    refine ⟨a + b, I.add_mem ha hb, ?_⟩
    have := Ideal.add_mem _ hxa hyb
    rw [map_add]
    convert this using 1
    ring
  zero_mem' := ⟨0, I.zero_mem, by simp⟩
  smul_mem' := by
    rintro c x ⟨a, ha, hxa⟩
    obtain ⟨c0, hc0⟩ := exists_sub_algebraMap_mem_map_pow J hJ N c
    refine ⟨c0 * a, I.mul_mem_left c0 ha, ?_⟩
    have h1 := Ideal.mul_mem_left _ c hxa
    have h2 := Ideal.mul_mem_right (algebraMap B (AdicCompletion J B) a) _ hc0
    have := Ideal.add_mem _ h1 h2
    rw [smul_eq_mul, map_mul]
    convert this using 1
    ring

theorem mem_of_algebraMap_mem_map_of_pow_le {I : Ideal B} {N : ℕ} (hI : J ^ N ≤ I) (b : B)
    (h : algebraMap B (AdicCompletion J B) b ∈ I.map (algebraMap B (AdicCompletion J B))) : b ∈ I := by
  have hle : I.map (algebraMap B (AdicCompletion J B)) ≤ adicNeighborhoodIdeal J hJ I N := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact ⟨a, ha, by simp⟩
  obtain ⟨b', hb', hbb'⟩ := hle h
  rw [← map_sub] at hbb'
  have h3 := hI (mem_pow_of_algebraMap_mem_map_pow J hJ N _ hbb')
  have : b = (b - b') + b' := by ring
  rw [this]
  exact I.add_mem h3 hb'

end

section

theorem eq_zero_of_single_one_mul_eq_zero {k : Type*} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (q : Q)
    (f : AddMonoidAlgebra k Q) (h : AddMonoidAlgebra.single q 1 * f = 0) : f = 0 := by
  ext a
  have h1 := congrArg (fun g : AddMonoidAlgebra k Q => g.coeff (q + a)) h
  simp only [AddMonoidAlgebra.coeff_single_mul_add, one_mul, AddMonoidAlgebra.coeff_zero] at h1
  simp [h1]

theorem eq_zero_of_toricMonomial_mul_eq_zero {k : Type*} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (c : ℕ) (q : Q)
    (P : ToricPolynomialRing k Q c) (h : toricMonomial k Q c q * P = 0) : P = 0 := by
  ext m : 1
  have h1 := congrArg (fun g : ToricPolynomialRing k Q c => MvPolynomial.coeff m g) h
  simp only [toricMonomial, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero_apply] at h1
  rw [MvPolynomial.coeff_zero_apply]
  exact eq_zero_of_single_one_mul_eq_zero q _ h1

theorem isRegular_toricMonomial {k : Type*} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (c : ℕ) (q : Q) :
    IsRegular (toricMonomial k Q c q) := by
  have hl : IsLeftRegular (toricMonomial k Q c q) := by
    intro a b hab
    have : toricMonomial k Q c q * (a - b) = 0 := by simp only at hab; rw [mul_sub, hab, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_toricMonomial_mul_eq_zero c q _ this)
  exact ⟨hl, hl.right_of_commute (fun _ => mul_comm _ _)⟩

end

section
variable {p r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {X : Type w} [CommRing X]

theorem mem_span_natCast_of_interiorCharacter_mul_mem (T : ToricChart p Q c X) (s : X) (h : T.interiorCharacter * s ∈ Ideal.span {((p : ℕ) : X)}) :
    s ∈ Ideal.span {((p : ℕ) : X)} := by
  obtain ⟨φ, ⟨hφχ, _⟩, hφ⟩ := T.flat1
  algebraize [φ]
  have hreg := Module.Flat.isSMulRegular_of_isRegular (M := X ⧸ Ideal.span {((p : ℕ) : X)})
    (isRegular_toricMonomial (k := ZMod p) (Q := Q) c T.α)
  rw [← Ideal.Quotient.eq_zero_iff_mem] at h ⊢
  apply hreg
  show toricMonomial (ZMod p) Q c T.α • (Ideal.Quotient.mk _ s : X ⧸ _) = toricMonomial (ZMod p) Q c T.α • 0
  rw [smul_zero, Algebra.smul_def, RingHom.algebraMap_toAlgebra, hφχ T.α, ← map_mul]
  exact h

theorem exists_eq_definingElement_mul_of_interiorCharacter_mul_eq (T : ToricChart p Q c X) (s u : X) (h : T.interiorCharacter * s = T.definingElement * u) : ∃ w, s = T.definingElement * w := by
  have e1 : ((p : ℕ) : X) * u = T.interiorCharacter * (s + T.g * u) := by
    rw [mul_add, h, ToricChart.definingElement]; ring
  have e2 : T.interiorCharacter * (s + T.g * u) ∈ Ideal.span {((p : ℕ) : X)} := by
    rw [← e1]; exact Ideal.mem_span_singleton'.mpr ⟨u, mul_comm _ _⟩
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (mem_span_natCast_of_interiorCharacter_mul_mem T _ e2)
  have e3 : ((p : ℕ) : X) * (u - T.interiorCharacter * w) = 0 := by
    rw [mul_sub, e1, ← hw]; ring
  have e4 := T.ptf _ e3
  refine ⟨w, ?_⟩
  rw [ToricChart.definingElement]
  linear_combination (-1 : X) * hw - T.g * e4

theorem exists_eq_definingElement_mul_of_interiorCharacter_pow_mul (T : ToricChart p Q c X) (N : ℕ) : ∀ s u : X, T.interiorCharacter ^ N * s = T.definingElement * u → ∃ w, s = T.definingElement * w := by
  induction N with
  | zero => intro s u h; exact ⟨u, by simpa using h⟩
  | succ N ih =>
    intro s u h
    obtain ⟨w, hw⟩ := ih (T.interiorCharacter * s) u (by rw [← h]; ring)
    exact exists_eq_definingElement_mul_of_interiorCharacter_mul_eq T s w hw

theorem eq_zero_of_mk_interiorCharacter_pow_mul_eq_zero (T : ToricChart p Q c X) (N : ℕ) (x : X ⧸ Ideal.span {T.definingElement})
    (h : Ideal.Quotient.mk _ (T.interiorCharacter ^ N) * x = 0) : x = 0 := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h
  obtain ⟨u, hu⟩ := h
  obtain ⟨w, hw⟩ := exists_eq_definingElement_mul_of_interiorCharacter_pow_mul T N s u (by rw [← hu, mul_comm])
  rw [Ideal.Quotient.eq_zero_iff_mem, hw]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

end

section
variable {X : Type*} [CommRing X] (P F χ g : X) (h : P = F + χ * g)
include h

theorem pow_mem_span_pair_pow (m : ℕ) : P ^ m ∈ Ideal.span {F, χ ^ m} := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
  have h0 : Ideal.Quotient.mk (Ideal.span {F, χ ^ m}) F = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
  have h1 : Ideal.Quotient.mk (Ideal.span {F, χ ^ m}) (χ ^ m) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  rw [h, map_add, map_mul, h0, zero_add, mul_pow, ← map_pow, h1, zero_mul]

theorem span_singleton_pow_le_span_pair_pow (m : ℕ) : Ideal.span {P} ^ m ≤ Ideal.span {F, χ ^ m} := by
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]; exact pow_mem_span_pair_pow P F χ g h m

theorem span_pair_pow_add_le_span_pair_pow (m : ℕ) : Ideal.span {P, χ} ^ (m + m) ≤ Ideal.span {F, χ ^ m} := by
  rw [Ideal.span_insert]
  refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le (span_singleton_pow_le_span_pair_pow P F χ g h m) ?_)
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

end

theorem map_span_pair_pow {X Y : Type*} [CommRing X] [CommRing Y] (f : X →+* Y) (a b : X) (m : ℕ) :
    (Ideal.span {a, b ^ m}).map f = Ideal.span {f a, (f b) ^ m} := by
  rw [Ideal.map_span, Set.image_pair, map_pow]

section
variable {p r r' c : ℕ} [Fact p.Prime] {Q : AddSubmonoid (Fin r → ℤ)} {Q' : AddSubmonoid (Fin r' → ℤ)} {S : Type w}
  [CommRing S]

noncomputable def baseChangeIncludeRight (T : ToricFPair p Q c S) (f : Q →+ Q') :
    letI := algebraMonoidAlgebra T; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f; S →+* ToricCompletedBaseChange.BaseChange Q Q' S :=
  letI := algebraMonoidAlgebra T; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
  (Algebra.TensorProduct.includeRight (R := AddMonoidAlgebra ULiftInt.{w} Q) (A := AddMonoidAlgebra ULiftInt.{w} Q')).toRingHom

theorem baseChangeIncludeRight_apply (T : ToricFPair p Q c S) (f : Q →+ Q') (s : S) :
    letI := algebraMonoidAlgebra T; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f; baseChangeIncludeRight T f s = (1 : AddMonoidAlgebra ULiftInt.{w} Q') ⊗ₜ s := rfl

theorem includeLeft_single_map_eq_includeRight_character (T : ToricFPair p Q c S) (f : Q →+ Q') (q : Q) :
    letI := algebraMonoidAlgebra T; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
    (AddMonoidAlgebra.single (f q) (1 : ULiftInt.{w}) ⊗ₜ[AddMonoidAlgebra ULiftInt.{w} Q] (1 : S) : ToricCompletedBaseChange.BaseChange Q Q' S) =
      baseChangeIncludeRight T f (T.χ (Multiplicative.ofAdd q)) := by
  letI := algebraMonoidAlgebra T; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
  rw [baseChangeIncludeRight_apply, ← FaceRetraction.algebraMonoidAlgebra_single T q, ← ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom_algebraMap_single f q, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one (AddMonoidAlgebra.single q 1), ← TensorProduct.smul_tmul]

variable (p) in
noncomputable def primeAndMonomialIdeal (T : ToricFPair p Q c S) (f : Q →+ Q') (a : Q') :
    letI := algebraMonoidAlgebra T; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f; Ideal (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) :=
  letI := algebraMonoidAlgebra T; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
  Ideal.span {((p : ℕ) : ToricCompletedBaseChange.CompletedBaseChange p Q Q' S), ToricCompletedBaseChange.baseChangeChart p Q Q' S (Multiplicative.ofAdd a)}

noncomputable def completedBaseChangePair (hp : p.Prime) (hToricFPairFlatOverMonoidAlgebra : ToricFPairFlatOverMonoidAlgebra.{w} p) (hCN : AdicCompletionNoetherian.{w})
    (hRP : FormallyEtaleOfRelativelyPerfect.{w, w} p) (hCR : AdicCompletionIsRelativelyPerfect.{w} p) (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{w, w, w})
    (T : ToricFPair p Q c S) (hQ' : IsToric Q') (f : Q →+ Q') (a : Q') :
    letI := algebraMonoidAlgebra T; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
    ToricFPair p Q' c (AdicCompletion (primeAndMonomialIdeal p T f a) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S)) :=
  letI := algebraMonoidAlgebra T; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
  AdicCompletionToricPair.adicCompletionToricFPair hCN hRP hCR hFL (AdicCompletionToricPair.toNoncompleteToricFPair (ToricCompletedBaseChange.baseChangeToricFPair hp hToricFPairFlatOverMonoidAlgebra hCN T hQ' f)) (primeAndMonomialIdeal p T f a)
    (Ideal.subset_span (Set.mem_insert _ _))

noncomputable def baseChangeToCompletion (T : ToricFPair p Q c S) (f : Q →+ Q') (a : Q') :
    letI := algebraMonoidAlgebra T; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
    ToricCompletedBaseChange.BaseChange Q Q' S →+* AdicCompletion (primeAndMonomialIdeal p T f a) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) :=
  letI := algebraMonoidAlgebra T; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
  (algebraMap (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) _).comp (algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S))

noncomputable def completedBaseChangeChart (hp : p.Prime) (hToricFPairFlatOverMonoidAlgebra : ToricFPairFlatOverMonoidAlgebra.{w} p) (hCN : AdicCompletionNoetherian.{w})
    (hRP : FormallyEtaleOfRelativelyPerfect.{w, w} p) (hCR : AdicCompletionIsRelativelyPerfect.{w} p) (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{w, w, w})
    (T : ToricChart p Q c S) (hQ' : IsToric Q') (f : Q →+ Q') (a : Q') (ha : IsInterior Q' (a : Fin r' → ℤ)) :
    letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
    ToricChart p Q' c (AdicCompletion (primeAndMonomialIdeal p T.toToricFPair f a) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S)) :=
  letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
  { completedBaseChangePair hp hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL T.toToricFPair hQ' f a with
    α := a
    αint := ha
    g := baseChangeToCompletion T.toToricFPair f a (baseChangeIncludeRight T.toToricFPair f T.g)
    isAdicComplete_span_p_interiorCharacter := by
      have h := AdicCompletion.isAdicComplete_self (primeAndMonomialIdeal p T.toToricFPair f a)
        (Submodule.fg_span (Set.toFinite _))
      rw [primeAndMonomialIdeal, Ideal.map_span, Set.image_pair, map_natCast] at h
      exact h }

end

section
variable {p r r' c : ℕ} [Fact p.Prime] {Q : AddSubmonoid (Fin r → ℤ)} {Q' : AddSubmonoid (Fin r' → ℤ)} {S : Type w}
  [CommRing S]

theorem baseChangeToCompletion_apply (T : ToricFPair p Q c S) (f : Q →+ Q') (a : Q') :
    letI := algebraMonoidAlgebra T; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
    ∀ x : ToricCompletedBaseChange.BaseChange Q Q' S, baseChangeToCompletion T f a x = algebraMap (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) (AdicCompletion (primeAndMonomialIdeal p T f a)
      (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S)) (algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) x) := fun _ => rfl

theorem natCast_eq_includeRight_definingElement_add_mul (T : ToricChart p Q c S) (f : Q →+ Q') :
    letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
    ((p : ℕ) : ToricCompletedBaseChange.BaseChange Q Q' S) = baseChangeIncludeRight T.toToricFPair f T.definingElement + baseChangeIncludeRight T.toToricFPair f T.interiorCharacter * baseChangeIncludeRight T.toToricFPair f T.g := by
  letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
  rw [← map_mul, ← map_add, ToricChart.definingElement, sub_add_cancel, map_natCast]

theorem primeAndMonomialIdeal_baseChange_eq (T : ToricChart p Q c S) (f : Q →+ Q') :
    letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
    primeAndMonomialIdeal p T.toToricFPair f (f T.α) = Ideal.span {((p : ℕ) : ToricCompletedBaseChange.CompletedBaseChange p Q Q' S),
      algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) (baseChangeIncludeRight T.toToricFPair f T.interiorCharacter)} := by
  letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
  rw [primeAndMonomialIdeal, ToricCompletedBaseChange.baseChangeChart_apply, includeLeft_single_map_eq_includeRight_character]; rfl

theorem baseChangeToCompletion_surjective_mod_span (T : ToricChart p Q c S) (f : Q →+ Q') (m : ℕ) :
    letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
    ∀ s : AdicCompletion (primeAndMonomialIdeal p T.toToricFPair f (f T.α)) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S), ∃ x : ToricCompletedBaseChange.BaseChange Q Q' S,
      s - baseChangeToCompletion T.toToricFPair f (f T.α) x ∈ Ideal.span {baseChangeToCompletion T.toToricFPair f (f T.α) (baseChangeIncludeRight T.toToricFPair f T.definingElement),
        (baseChangeToCompletion T.toToricFPair f (f T.α) (baseChangeIncludeRight T.toToricFPair f T.interiorCharacter)) ^ m} := by
  letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
  intro s
  have hR := natCast_eq_includeRight_definingElement_add_mul T f
  have hS : ((p : ℕ) : ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) =
      algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) (baseChangeIncludeRight T.toToricFPair f T.definingElement) +
      algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) (baseChangeIncludeRight T.toToricFPair f T.interiorCharacter) *
      algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) (baseChangeIncludeRight T.toToricFPair f T.g) := by
    rw [← map_mul, ← map_add, ← hR, map_natCast]
  have hle2 := span_pair_pow_add_le_span_pair_pow _ _ _ _ hS m
  rw [← primeAndMonomialIdeal_baseChange_eq T f] at hle2
  have hle1 := span_singleton_pow_le_span_pair_pow _ _ _ _ hR m
  obtain ⟨b, hb⟩ := exists_sub_algebraMap_mem_map_of_pow_le _ (Submodule.fg_span (Set.toFinite _)) hle2 s
  obtain ⟨x, hx⟩ := exists_sub_algebraMap_mem_map_of_pow_le _ (Submodule.fg_span_singleton _) hle1 b
  refine ⟨x, ?_⟩
  rw [map_span_pair_pow] at hb hx
  have hx2 := Ideal.mem_map_of_mem (algebraMap (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S)
    (AdicCompletion (primeAndMonomialIdeal p T.toToricFPair f (f T.α)) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S))) hx
  rw [map_span_pair_pow] at hx2
  simp only [baseChangeToCompletion_apply]
  have e : s - algebraMap (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) (AdicCompletion (primeAndMonomialIdeal p T.toToricFPair f (f T.α)) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S))
      (algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) x) =
      (s - algebraMap _ _ b) + algebraMap (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S)
        (AdicCompletion (primeAndMonomialIdeal p T.toToricFPair f (f T.α)) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S))
        (b - algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) x) := by
    rw [RingHom.map_sub]; ring
  rw [e]
  exact Ideal.add_mem _ hb hx2

theorem baseChangeToCompletion_quotient_injective (T : ToricChart p Q c S) (f : Q →+ Q') (m : ℕ) :
    letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
    ∀ x : ToricCompletedBaseChange.BaseChange Q Q' S, baseChangeToCompletion T.toToricFPair f (f T.α) x ∈
      Ideal.span {baseChangeToCompletion T.toToricFPair f (f T.α) (baseChangeIncludeRight T.toToricFPair f T.definingElement),
        (baseChangeToCompletion T.toToricFPair f (f T.α) (baseChangeIncludeRight T.toToricFPair f T.interiorCharacter)) ^ m} →
      x ∈ Ideal.span {baseChangeIncludeRight T.toToricFPair f T.definingElement, (baseChangeIncludeRight T.toToricFPair f T.interiorCharacter) ^ m} := by
  letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
  intro x hx
  have hR := natCast_eq_includeRight_definingElement_add_mul T f
  have hS : ((p : ℕ) : ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) =
      algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) (baseChangeIncludeRight T.toToricFPair f T.definingElement) +
      algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) (baseChangeIncludeRight T.toToricFPair f T.interiorCharacter) *
      algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) (baseChangeIncludeRight T.toToricFPair f T.g) := by
    rw [← map_mul, ← map_add, ← hR, map_natCast]
  have hle2 := span_pair_pow_add_le_span_pair_pow _ _ _ _ hS m
  rw [← primeAndMonomialIdeal_baseChange_eq T f] at hle2
  have hle1 := span_singleton_pow_le_span_pair_pow _ _ _ _ hR m
  have h2 := mem_of_algebraMap_mem_map_of_pow_le _ (Submodule.fg_span (Set.toFinite _)) hle2
    (algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) x) (by rw [map_span_pair_pow]; exact hx)
  rw [← map_span_pair_pow] at h2
  exact mem_of_algebraMap_mem_map_of_pow_le _ (Submodule.fg_span_singleton _) hle1 x h2

end
end ToricBaseChange
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
