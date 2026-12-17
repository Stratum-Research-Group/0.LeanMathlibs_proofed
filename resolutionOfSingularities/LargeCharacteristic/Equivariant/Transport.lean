import LargeCharacteristic.Stage.CentreIdealLocalisation
import LargeCharacteristic.Stage.FiltrationLocalisation
import LargeCharacteristic.Stage.PhaseOneFiltration
import LargeCharacteristic.Stage.PhaseTwo

noncomputable section

universe u

namespace LargeCharacteristic.Equivariant

open AffineStage

section Ring

variable {R R' : Type*} [CommRing R] [CommRing R'] {r : ℕ}

theorem isLocalization_away_one (ρ : R →+* R') (hρ : Function.Bijective ρ) :
    letI := ρ.toAlgebra
    IsLocalization.Away (1 : R) R' := by
  let _ := ρ.toAlgebra
  exact IsLocalization.away_of_isUnit_of_bijective R' isUnit_one hρ

theorem exists_algebraHom (st : AffineStage R r) (st' : AffineStage R' r) (ρ : R →+* R')
    (hJ : ∀ l, st'.J l = (st.J l).map ρ) :
    ∃ ψ : st.algebra →+* st'.algebra, ∀ (x : st.algebra) (l : Fin r → ℤ),
      (ψ x : Laurent R' r).coeff l = ρ ((x : Laurent R r).coeff l) := by
  classical
  have hmem : ∀ x : st.algebra,
      (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) ρ) (x : Laurent R r) ∈ st'.algebra := by
    intro x
    refine st'.mem_algebra.2 fun l => ?_
    rw [AddMonoidAlgebra.coeff_mapRingHom, hJ]
    exact Ideal.mem_map_of_mem _ (x.2 l)
  exact ⟨((AddMonoidAlgebra.mapRingHom (Fin r → ℤ) ρ).comp st.algebra.val.toRingHom).codRestrict _
    hmem, fun x l => AddMonoidAlgebra.coeff_mapRingHom _ _ _⟩

theorem isLocalization_away_one_algebra (st : AffineStage R r) (st' : AffineStage R' r)
    (ρ : R →+* R') (hρ : Function.Bijective ρ) (hJ : ∀ l, st'.J l = (st.J l).map ρ)
    (ψ : st.algebra →+* st'.algebra)
    (hψ : ∀ (x : st.algebra) (l : Fin r → ℤ),
      (ψ x : Laurent R' r).coeff l = ρ ((x : Laurent R r).coeff l)) :
    letI := ψ.toAlgebra
    IsLocalization.Away (algebraMap R st.algebra 1) st'.algebra := by
  classical
  have hinj : Function.Injective ψ := by
    intro x y hxy
    apply Subtype.ext
    rw [← AddMonoidAlgebra.coeff_inj]
    ext l
    apply hρ.1
    rw [← hψ, ← hψ, hxy]
  have hsurj : Function.Surjective ψ := by
    intro z
    let e := RingEquiv.ofBijective ρ hρ
    have hx : ∀ l, e.symm ((z : Laurent R' r).coeff l) ∈ st.J l := by
      intro l
      have hz : (z : Laurent R' r).coeff l ∈ (st.J l).map ρ := hJ l ▸ z.2 l
      obtain ⟨a, ha, hae⟩ := (Ideal.mem_map_iff_of_surjective ρ hρ.2).1 hz
      have he : e.symm ((z : Laurent R' r).coeff l) = a := by
        rw [← hae]
        exact e.symm_apply_apply a
      rw [he]
      exact ha
    refine ⟨⟨AddMonoidAlgebra.mapRingHom (Fin r → ℤ) e.symm.toRingHom (z : Laurent R' r),
      st.mem_algebra.2 fun l => ?_⟩, ?_⟩
    · rw [AddMonoidAlgebra.coeff_mapRingHom]
      exact hx l
    · apply Subtype.ext
      rw [← AddMonoidAlgebra.coeff_inj]
      ext l
      rw [hψ]
      simp only [AddMonoidAlgebra.coeff_mapRingHom]
      exact e.apply_symm_apply _
  let _ := ψ.toAlgebra
  exact IsLocalization.away_of_isUnit_of_bijective _ (by rw [map_one]; exact isUnit_one)
    ⟨hinj, hsurj⟩

theorem nextIdeal_map {st : AffineStage R r} {st' : AffineStage R' r} (D : st.StageFiltration)
    (D' : st'.StageFiltration) (ρ : R →+* R') (hρ : Function.Bijective ρ)
    (hJ : ∀ l, st'.J l = (st.J l).map ρ) (ψ : st.algebra →+* st'.algebra)
    (hψ : ∀ (x : st.algebra) (l : Fin r → ℤ),
      (ψ x : Laurent R' r).coeff l = ρ ((x : Laurent R r).coeff l))
    (hFF : ∀ i, D'.FF i = (D.FF i).map ψ) (hnu : D'.nu = D.nu) (heps : D'.eps = D.eps)
    (v : Fin (r + 1) → ℤ) : D'.nextIdeal v = (D.nextIdeal v).map ρ := by
  have hdeg : D'.degreeMap = D.degreeMap := by
    ext w : 1
    simp only [StageFiltration.degreeMap, hnu, heps]
  simp only [StageFiltration.nextIdeal]
  rw [hdeg]
  exact StageFiltration.plusIdeal_map_of_isLocalization D D' ρ 1 (isLocalization_away_one ρ hρ)
    ψ hψ hJ hFF _

theorem chiFiltration_map (st : AffineStage R r) (st' : AffineStage R' r) {n : ℕ}
    (χ : (Fin r → ℤ) →+ ZMod n) (ρ : R →+* R') (hρ : Function.Bijective ρ)
    (hJ : ∀ l, st'.J l = (st.J l).map ρ) (ψ : st.algebra →+* st'.algebra)
    (hψ : ∀ (x : st.algebra) (l : Fin r → ℤ),
      (ψ x : Laurent R' r).coeff l = ρ ((x : Laurent R r).coeff l)) (i : ℤ) :
    st'.chiFiltration χ i = (st.chiFiltration χ i).map ψ := by
  exact st.chiFiltration_map_of_isLocalization χ st' ρ ψ hψ 1
    (isLocalization_away_one_algebra st st' ρ hρ hJ ψ hψ) i

end Ring

section PhaseOne

variable {k : Type u} [Field k] {d : ℕ} (I : StageInvariant k d)
variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R'] {r : ℕ}

theorem phaseOneFiltration_map {st : AffineStage R r} {st' : AffineStage R' r} (ρ : R →+* R')
    (hρ : Function.Bijective ρ) (hρk : ∀ c : k, ρ (algebraMap k R c) = algebraMap k R' c)
    (hJ : ∀ l, st'.J l = (st.J l).map ρ) (hlam : st'.lam = st.lam)
    (ψ : st.algebra →+* st'.algebra)
    (hψ : ∀ (x : st.algebra) (l : Fin r → ℤ),
      (ψ x : Laurent R' r).coeff l = ρ ((x : Laurent R r).coeff l))
    (io₀ : Lex (ℕᵒᵈ × ENNReal)) (ep₀ : Fin r → ℝ) (h : PhaseOneSetting I st io₀)
    (h' : PhaseOneSetting I st' io₀) (N : ℕ) (i : ℤ) :
    phaseOneFiltration I st' io₀ ep₀ N i = (phaseOneFiltration I st io₀ ep₀ N i).map ψ := by
  show generatedFiltration _ _ = (generatedFiltration _ _).map ψ
  rw [generatedFiltration_map]
  exact generatedFiltration_congr (fun b hb hb' =>
    centreIdealLocalisation_map_eq I ρ ψ hψ hρk 1
      (isLocalization_away_one_algebra st st' ρ hρ hJ ψ hψ) hlam io₀ ep₀ h h' b hb hb') _

end PhaseOne

end LargeCharacteristic.Equivariant

end
