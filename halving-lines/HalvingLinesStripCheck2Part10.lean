module

public import HalvingLinesStripData2

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate2_chunk80 : stripCertificateChunkCheck30 2 stripCertificate2 20480 = true := by
  decide +kernel

theorem stripCertificate2_chunk81 : stripCertificateChunkCheck30 2 stripCertificate2 20736 = true := by
  decide +kernel

theorem stripCertificate2_chunk82 : stripCertificateChunkCheck30 2 stripCertificate2 20992 = true := by
  decide +kernel

theorem stripCertificate2_chunk83 : stripCertificateChunkCheck30 2 stripCertificate2 21248 = true := by
  decide +kernel

theorem stripCertificate2_chunk84 : stripCertificateChunkCheck30 2 stripCertificate2 21504 = true := by
  decide +kernel

theorem stripCertificate2_chunk85 : stripCertificateChunkCheck30 2 stripCertificate2 21760 = true := by
  decide +kernel

theorem stripCertificate2_chunk86 : stripCertificateChunkCheck30 2 stripCertificate2 22016 = true := by
  decide +kernel

theorem stripCertificate2_chunk87 : stripCertificateChunkCheck30 2 stripCertificate2 22272 = true := by
  decide +kernel

end HalvingLines
