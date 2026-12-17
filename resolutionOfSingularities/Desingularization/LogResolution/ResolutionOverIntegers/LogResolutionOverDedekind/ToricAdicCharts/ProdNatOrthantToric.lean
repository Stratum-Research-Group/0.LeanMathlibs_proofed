import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.MonoidAlgebraSplitting
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe u w

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.VariableSplitting
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem unitMonomial_append_zero {r₁ b : ℕ} (e : Fin (r₁ + b) → Kˣ) (a : Fin r₁ → ℤ) :
    unitMonomial e (Fin.append a 0) = unitMonomial (fun i => e (Fin.castAdd b i)) a := by
  simp [unitMonomial, Fin.prod_univ_add]

theorem unitMonomial_append_single {r₁ b : ℕ} (e : Fin (r₁ + b) → Kˣ) (j : Fin b) :
    unitMonomial e (Fin.append 0 (Pi.single j 1)) = ((e (Fin.natAdd r₁ j) : Kˣ) : K) := by
  simp only [unitMonomial, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply, zpow_zero,
    Finset.prod_const_one, one_mul]
  rw [Finset.prod_eq_single j (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ j) h)]
  simp

def fstHom (r₁ b : ℕ) : (Fin (r₁ + b) → ℤ) →+ (Fin r₁ → ℤ) where
  toFun x i := x (Fin.castAdd b i)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem isToric_of_isProdNatOrthant {r₁ b : ℕ} {Q : AddSubmonoid (Fin (r₁ + b) → ℤ)} {Q₁ : AddSubmonoid (Fin r₁ → ℤ)}
    (hQ : IsProdNatOrthant Q Q₁) (hT : IsToric Q) : IsToric Q₁ := by
  have hmap : Q₁ = Q.map (fstHom r₁ b) := by
    ext x; constructor
    · intro hx; exact ⟨(inl hQ ⟨x, hx⟩).1, (inl hQ ⟨x, hx⟩).2, by funext i; simp [fstHom, inl]⟩
    · rintro ⟨q, hq, rfl⟩; exact ((hQ q).1 hq).1
  refine ⟨hmap ▸ hT.1.map _, fun a n hn ha => ?_, ?_⟩
  · have h2 : n • Fin.append a (0 : Fin b → ℤ) ∈ Q := by
      have e : n • Fin.append a (0 : Fin b → ℤ) = Fin.append (n • a) 0 := by
        funext i; refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp
      rw [e, hQ]; refine ⟨?_, fun j => by simp⟩
      convert ha using 1; funext i; simp
    have h3 := hT.2.1 _ n hn h2
    convert ((hQ _).1 h3).1 using 1; funext i; simp
  · rw [eq_top_iff]; intro z _
    have hz : Fin.append z (0 : Fin b → ℤ) ∈ AddSubgroup.closure (Q : Set (Fin (r₁ + b) → ℤ)) := by
      rw [hT.2.2]; exact AddSubgroup.mem_top _
    have h := AddSubgroup.mem_map_of_mem (fstHom r₁ b) hz
    rw [AddMonoidHom.map_closure] at h
    have hsub : AddSubgroup.closure ((fstHom r₁ b) '' (Q : Set (Fin (r₁ + b) → ℤ))) ≤
        AddSubgroup.closure (Q₁ : Set (Fin r₁ → ℤ)) := by
      apply AddSubgroup.closure_mono
      rintro _ ⟨q, hq, rfl⟩; exact ((hQ q).1 hq).1
    have hz' : fstHom r₁ b (Fin.append z 0) = z := by funext i; simp [fstHom]
    exact hz' ▸ hsub h

end

section
variable {r₁ b : ℕ} {Q : AddSubmonoid (Fin (r₁ + b) → ℤ)} {Q₁ : AddSubmonoid (Fin r₁ → ℤ)} (hQ : IsProdNatOrthant Q Q₁)

theorem formallyEtale_of_bijective {R : Type u} {S : Type w} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Bijective f) : f.FormallyEtale := by
  letI := f.toAlgebra
  show Algebra.FormallyEtale R S
  exact Algebra.FormallyEtale.of_equiv (AlgEquiv.ofBijective (Algebra.ofId R S) hf)

theorem mergeHom_bijective (k : Type u) [CommRing k] (c : ℕ) : Function.Bijective (mergeHom (k := k) hQ c) :=
  Function.bijective_iff_has_inverse.2 ⟨splitHom hQ c, fun x => RingHom.congr_fun (splitHom_comp_mergeHom hQ c) x,
    fun x => RingHom.congr_fun (mergeHom_comp_splitHom hQ c) x⟩

def inlHom : Q₁ →+ Q where
  toFun := inl hQ
  map_zero' := inl_zero hQ
  map_add' := inl_add hQ

theorem isToricPolynomialCompatible_mergeHom {S : Type w} [CommRing S] (c N : ℕ) (χ : Multiplicative Q →* S) (y : Fin c → S)
    (φ : ToricPolynomialRing (ZMod N) Q c →+* S ⧸ Ideal.span {(N : S)}) (h : IsToricPolynomialCompatible Q c N χ y φ) :
    IsToricPolynomialCompatible Q₁ (c + b) N (χ.comp (inlHom hQ).toMultiplicative)
      (Fin.append y (fun j => χ (Multiplicative.ofAdd (unitVector hQ j)))) (φ.comp (mergeHom hQ c)) := by
  refine ⟨fun q => ?_, fun i => ?_⟩
  · rw [RingHom.comp_apply, mergeHom_toricMonomial, h.1]; rfl
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [RingHom.comp_apply, mergeHom_X_castAdd, h.2, Fin.append_left]
    · rw [RingHom.comp_apply, mergeHom_X_natAdd, h.1, Fin.append_right]

def pairOfProdNat (p : ℕ) {c : ℕ} {S : Type w} [CommRing S] (P : ToricFPair p Q c S) : ToricFPair p Q₁ (c + b) S where
  toric := isToric_of_isProdNatOrthant hQ P.toric
  χ := P.χ.comp (inlHom hQ).toMultiplicative
  y := Fin.append P.y (fun j => P.χ (Multiplicative.ofAdd (unitVector hQ j)))
  noeth := P.noeth
  ptf := P.ptf
  complete := P.complete
  ffin := P.ffin
  flat1 := by
    obtain ⟨φ, hc, hf⟩ := P.flat1
    exact ⟨φ.comp (mergeHom hQ c), isToricPolynomialCompatible_mergeHom hQ c p P.χ P.y φ hc,
      RingHom.Flat.comp (RingHom.Flat.of_bijective (mergeHom_bijective hQ _ c)) hf⟩
  fe := fun n hn => by
    obtain ⟨φ, hc, hf⟩ := P.fe n hn
    exact ⟨φ.comp (mergeHom hQ c), isToricPolynomialCompatible_mergeHom hQ c (p ^ n) P.χ P.y φ hc,
      RingHom.FormallyEtale.comp (formallyEtale_of_bijective _ (mergeHom_bijective hQ _ c)) hf⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.VariableSplitting
