import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerDifferentialRank
open IsLocalRing TensorProduct KaehlerDifferential Module

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

variable (p : ℕ) [hp : Fact p.Prime]

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis

namespace KaehlerDifferentialPBasis

omit hp in
theorem finite_kaehlerDifferential_int_of_isLocalization (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [iA : Algebra ℤ A]
    [iB : Algebra ℤ B] (M : Submonoid A) [IsLocalization M B] [Module.Finite A Ω[A⁄ℤ]] :
    Module.Finite B Ω[B⁄ℤ] := by
  obtain rfl : iA = Ring.toIntAlgebra A := Subsingleton.elim _ _
  obtain rfl : iB = Ring.toIntAlgebra B := Subsingleton.elim _ _
  exact finite_kaehlerDifferential_of_isLocalization A B M

omit hp in
theorem finite_kaehlerDifferential_of_finiteType_of_hasPDegree (k A : Type u) [Field k] [CharP k p] [Fact p.Prime] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [iA : Algebra ℤ A] (e : ℕ) (hk : HasPDegree p k e) : Module.Finite A Ω[A⁄ℤ] := by
  obtain rfl : iA = Ring.toIntAlgebra A := Subsingleton.elim _ _
  exact finite_kaehlerDifferential_of_hasPDegree p k A e hk

omit hp in
theorem finrank_kaehlerDifferential_int_of_hasPDegree [Fact p.Prime] (K : Type u) [CommRing K] [CharP K p] [Nontrivial K]
    [iK : Algebra ℤ K] (n : ℕ) (h : HasPDegree p K n) : finrank K Ω[K⁄ℤ] = n := by
  obtain rfl : iK = Ring.toIntAlgebra K := Subsingleton.elim _ _
  exact (finrank_kaehlerDifferential_of_hasPDegree p K n h).1

theorem finrank_residueField_tensor_kaehler_eq_cotangentSpace_add (hFS : FormallySmoothOfPBasis.{u} p) (B : Type u) [CommRing B] [IsLocalRing B]
    [CharP (ResidueField B) p] [Algebra (ZMod p) B] [iB : Algebra ℤ B] [iκ : Algebra ℤ (ResidueField B)]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → ResidueField B) (ht : IsPBasis p t) [Module.Finite B Ω[B⁄ℤ]] :
    finrank (ResidueField B) (ResidueField B ⊗[B] Ω[B⁄ℤ]) =
      finrank (ResidueField B) (CotangentSpace B) + finrank (ResidueField B) Ω[ResidueField B⁄ℤ] := by
  obtain rfl : iB = Ring.toIntAlgebra B := Subsingleton.elim _ _
  obtain rfl : iκ = Ring.toIntAlgebra (ResidueField B) := Subsingleton.elim _ _
  exact finrank_residueField_tensor_kaehlerDifferential p hFS B t ht

end KaehlerDifferentialPBasis

theorem regularIffKaehlerLocallyGenerated_of_formallySmoothOfPBasis (hFS : FormallySmoothOfPBasis.{u} p) (hFP : HasUniquePDegreeOfFrobeniusFinite.{u} p) (hFg : PDegreeAddTrdeg.{u} p) :
    RegularIffKaehlerLocallyGenerated.{u} p := by
  intro k A _ _ _ _ _ _ _ hk D hD q
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨⟨e, he⟩, -⟩ := hFP k hk
  let B := Localization.AtPrime q.asIdeal
  let K := FractionRing A
  have : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP (ResidueField B) p :=
    charP_of_injective_algebraMap (algebraMap k (ResidueField B)).injective p
  let _ : Algebra (ZMod p) B := ZMod.algebra B p
  have : Module.Finite A Ω[A⁄ℤ] := finite_kaehlerDifferential_of_finiteType_of_hasPDegree p k A e he
  have : Module.Finite B Ω[B⁄ℤ] := finite_kaehlerDifferential_int_of_isLocalization A B q.asIdeal.primeCompl
  obtain ⟨n, -, hn⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.exists_ringKrullDim_eq_and_trdeg_eq k A
  have hnK : Algebra.trdeg k K = n := by rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing, hn]
  obtain ⟨h, d, hh, hd, hhd⟩ := dimensionFormula k A n hnK q.asIdeal inferInstance
  have : Algebra.EssFiniteType k (ResidueField B) :=
    inferInstanceAs (Algebra.EssFiniteType k (B ⧸ maximalIdeal B))
  have hκd : Algebra.trdeg k (ResidueField B) = d := by
    have h2 := ((FractionRing.algEquiv (A ⧸ q.asIdeal) q.asIdeal.ResidueField).restrictScalars k).trdeg_eq
    rw [← hd]; exact h2.symm
  have hK : HasPDegree p K (e + n) := hFg k K e n he hnK
  have hDn : D = e + n := by
    rw [← finrank_kaehlerDifferential_int_of_hasPDegree p K D hD, finrank_kaehlerDifferential_int_of_hasPDegree p K (e + n) hK]
  obtain ⟨tκ, htκ⟩ := hFg k (ResidueField B) e d he hκd
  have hfib := finrank_residueField_tensor_kaehler_eq_cotangentSpace_add p hFS B tκ htκ
  rw [finrank_kaehlerDifferential_int_of_hasPDegree p (ResidueField B) (e + d) ⟨tκ, htκ⟩] at hfib
  have hdim : ringKrullDim B = (h : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal B, hh]; rfl
  have hge : h ≤ finrank (ResidueField B) (CotangentSpace B) := by
    have h1 := ringKrullDim_le_spanFinrank_maximalIdeal B
    rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, hdim] at h1
    exact_mod_cast h1
  rw [exists_generators_iff_finrank_residueField_tensor_le (B := B) q.asIdeal (KaehlerDifferential.map ℤ ℤ A B) D, IsRegularLocalRing.iff_finrank_cotangentSpace,
    hdim, hfib, hDn]
  constructor
  · intro hc
    have : finrank (ResidueField B) (CotangentSpace B) = h := by exact_mod_cast hc
    omega
  · intro hle
    have : finrank (ResidueField B) (CotangentSpace B) = h := by omega
    rw [this]

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents
