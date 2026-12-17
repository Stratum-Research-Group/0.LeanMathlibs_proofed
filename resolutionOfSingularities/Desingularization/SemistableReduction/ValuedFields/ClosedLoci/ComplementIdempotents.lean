import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.GaussNormMonomials
open scoped TensorProduct Topology
open Filter Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.ClopenFiniteLocus

variable {p j : ℕ} {P : Type u} [NormedField P] {G : GlobalFrame p j P} {Kh : Subfield G.E} {l : ℝ}
  {ι : Type u} {U : Ultrafilter ι} {zf : ι → (G.E ⊗[Kh] G.E → ℝ)} {Rz : ∀ α, Realization Kh l (zf α)}
  (D : UniformLimit (fun α => (Rz α).H) U)

def UniformLimit.firstIdempotent : G.E →+* D.R := D.family (fun α => (Rz α).ι₁) (fun α x => ((Rz α).iso.1 x).le)

def UniformLimit.secondIdempotent : G.E →+* D.R := D.family (fun α => (Rz α).ι₂) (fun α x => ((Rz α).iso.2 x).le)

def UniformLimit.pointVector : Fin j → D.R := D.vector (fun α => (Rz α).x) l (fun α m => ((Rz α).gauss.1 m).le)

def UniformLimit.ringComplement : Subfield D.S := (D.ringAtZero (fun α => (Rz α).domain)).topologicalClosure

lemma UniformLimit.basisVector_fst_mem (a : G.E) : D.firstIdempotent a ∈ D.restrictedRing (fun α => (Rz α).domain) := fun α => ((Rz α).mem a).1

lemma UniformLimit.basisVector_snd_mem (a : G.E) : D.secondIdempotent a ∈ D.restrictedRing (fun α => (Rz α).domain) := fun α => ((Rz α).mem a).2

def UniformLimit.limitAtZero (hC : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.algebraicClosure.{u}) (hl0 : 0 ≤ l) {z : G.E ⊗[Kh] G.E → ℝ} (hz : Tendsto zf (U : Filter ι) (𝓝 z)) :
    Realization Kh l z where
  H := D.S
  domain := D.ringComplement
  acyclic_domain := hC D.S (D.ringAtZero _) D.ringComplement (D.accPt_unitBall _ fun α => (Rz α).acyclic_domain) rfl
  isClosed_domain := Subfield.isClosed_topologicalClosure _
  ι₁ := D.φ.comp D.firstIdempotent
  ι₂ := D.φ.comp D.secondIdempotent
  iso := ⟨fun a => D.norm_family _ (fun α x => (Rz α).iso.1 x) a, fun a => D.norm_family _ (fun α x => (Rz α).iso.2 x) a⟩
  mem := fun a => ⟨Subfield.le_topologicalClosure _ (D.mem_unitBall.2 ⟨_, D.basisVector_fst_mem a, rfl⟩),
    Subfield.le_topologicalClosure _ (D.mem_unitBall.2 ⟨_, D.basisVector_snd_mem a, rfl⟩)⟩
  agree := fun a ha => congrArg D.φ (Subtype.ext (funext fun α => (Rz α).agree a ha))
  real := fun n a b => by
    simp only [RingHom.comp_apply, ← map_mul, ← map_sum]
    symm
    refine D.norm_eq ?_
    have h := tendsto_pi_nhds.1 hz (∑ i, a i ⊗ₜ b i)
    refine h.congr fun α => ?_
    rw [(Rz α).real]
    congr 1
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    rfl
  x := fun m => D.φ (D.pointVector m)
  gauss := D.gaussNorm_eq hl0 (fun α m => (Rz α).gauss.1 m) (fun α => (Rz α).gauss)

end Desingularization.SemistableReduction.RegularModels.HullDynamics.ClopenFiniteLocus
