module

public import HalvingLinesStripData2

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate2_chunk176 : stripCertificateChunkCheck30 2 stripCertificate2 45056 = true := by
  decide +kernel

theorem stripCertificate2_chunk177 : stripCertificateChunkCheck30 2 stripCertificate2 45312 = true := by
  decide +kernel

theorem stripCertificate2_chunk178 : stripCertificateChunkCheck30 2 stripCertificate2 45568 = true := by
  decide +kernel

theorem stripCertificate2_chunk179 : stripCertificateChunkCheck30 2 stripCertificate2 45824 = true := by
  decide +kernel

theorem stripCertificate2_chunk180 : stripCertificateChunkCheck30 2 stripCertificate2 46080 = true := by
  decide +kernel

theorem stripCertificate2_chunk181 : stripCertificateChunkCheck30 2 stripCertificate2 46336 = true := by
  decide +kernel

end HalvingLines
