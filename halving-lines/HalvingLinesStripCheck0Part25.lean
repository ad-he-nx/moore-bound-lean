module

public import HalvingLinesStripData0

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate0_chunk200 : stripCertificateChunkCheck30 0 stripCertificate0 51200 = true := by
  decide +kernel

theorem stripCertificate0_chunk201 : stripCertificateChunkCheck30 0 stripCertificate0 51456 = true := by
  decide +kernel

theorem stripCertificate0_chunk202 : stripCertificateChunkCheck30 0 stripCertificate0 51712 = true := by
  decide +kernel

theorem stripCertificate0_chunk203 : stripCertificateChunkCheck30 0 stripCertificate0 51968 = true := by
  decide +kernel

theorem stripCertificate0_chunk204 : stripCertificateChunkCheck30 0 stripCertificate0 52224 = true := by
  decide +kernel

theorem stripCertificate0_chunk205 : stripCertificateChunkCheck30 0 stripCertificate0 52480 = true := by
  decide +kernel

theorem stripCertificate0_chunk206 : stripCertificateChunkCheck30 0 stripCertificate0 52736 = true := by
  decide +kernel

theorem stripCertificate0_chunk207 : stripCertificateChunkCheck30 0 stripCertificate0 52992 = true := by
  decide +kernel

end HalvingLines
