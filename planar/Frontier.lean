import Planar.StreetEnd
import Verification.Audit

verify_environment Planar
#print axioms Planar.seeded_complete
#print axioms Planar.seeded_sound
#print axioms Planar.Sieve.Test.inspect
#print axioms Planar.Sieve.Stencil.exact_run
#print axioms Planar.Street.decode
#print axioms Planar.Street.compile_run
#print axioms Planar.Street.count
#print axioms Planar.Street.reachable
#print axioms Planar.Street.mortal_iff
#print axioms Planar.Street.planar_33
